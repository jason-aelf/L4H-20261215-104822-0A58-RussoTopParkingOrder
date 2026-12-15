import RussoParking.Orbit

namespace RussoParking

private def oddAt (j i : ℕ) := 4 * j + 1 - 2 * i
private def evenAt (j i : ℕ) := if i = 0 then 4 * j + 3 else 4 * j + 4 - 2 * i

private theorem net_zero (j x : ℕ) :
    penultimateNetInv (4 * j + 4) x =
      if x = 1 then 4 * j + 1 else if x = 2 then 4 * j + 3
      else if 3 ≤ x ∧ x ≤ 4 * j + 2 then x - 2
      else if x = 4 * j + 3 then 4 * j + 2 else x := by
  have hm : (4 * j + 4) % 4 = 0 := by omega
  unfold penultimateNetInv cyclicLowerNetInv penultimateCycleInv
  by_cases h1 : x = 1
  · rw [ite_eq_left h1]
    simp only [hm, ite_true]
    repeat first | omega | split
  · rw [ite_eq_right h1]
    by_cases hmid : 2 ≤ x ∧ x ≤ 4 * j + 4 - 2
    · rw [ite_eq_left hmid]
      simp only [hm, ite_true]
      repeat first | omega | split
    · rw [ite_eq_right hmid]
      simp only [hm, ite_true]
      repeat first | omega | split

private theorem odd_cycle (j i : ℕ) (hi : i < 2 * j + 1) :
    penultimateNetInv (4 * j + 4) (oddAt j i) = oddAt j ((i + 1) % (2 * j + 1)) := by
  rw [net_zero]
  unfold oddAt
  by_cases h : i + 1 < 2 * j + 1
  · rw [Nat.mod_eq_of_lt h]
    repeat first | omega | split
  · rw [show i + 1 = 2 * j + 1 by omega, Nat.mod_self]
    repeat first | omega | split

private theorem even_cycle (j i : ℕ) (hi : i < 2 * j + 2) :
    penultimateNetInv (4 * j + 4) (evenAt j i) = evenAt j ((i + 1) % (2 * j + 2)) := by
  rw [net_zero]
  unfold evenAt
  by_cases h : i + 1 < 2 * j + 2
  · rw [Nat.mod_eq_of_lt h]
    repeat first | omega | split
  · rw [show i + 1 = 2 * j + 2 by omega, Nat.mod_self]
    repeat first | omega | split

private theorem odd_power (j i : ℕ) (hi : i < 2 * j + 1) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) (oddAt j i) =
      oddAt j ((i + 2) % (2 * j + 1)) := by
  nth_rw 1 [← Nat.mod_eq_of_lt hi]
  rw [iterate_cycle _ _ (by omega) (odd_cycle j)]
  congr 1
  rw [show i + (4 * j + 4) = (i + 2) + 2 * (2 * j + 1) by omega,
    Nat.add_mul_mod_self_right]

private theorem even_power (j i : ℕ) (hi : i < 2 * j + 2) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) (evenAt j i) = evenAt j i := by
  nth_rw 1 [← Nat.mod_eq_of_lt hi]
  rw [iterate_cycle _ _ (by omega) (even_cycle j)]
  rw [show i + (4 * j + 4) = i + 2 * (2 * j + 2) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

private theorem power_top (j : ℕ) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) (4 * j + 4) = 4 * j + 4 := by
  apply iterate_fixed
  rw [net_zero]
  repeat first | omega | split

private theorem power_even (j x : ℕ) (hmin : 2 ≤ x) (hmax : x ≤ 4 * j + 2)
    (hparity : x % 2 = 0) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) x = x := by
  let i := (4 * j + 4 - x) / 2
  have hi : i < 2 * j + 2 := by dsimp [i]; omega
  have he : evenAt j i = x := by unfold evenAt i; rw [ite_eq_right (by omega)]; omega
  rw [← he, even_power j i hi]

private theorem power_penultimate (j : ℕ) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) (4 * j + 3) = 4 * j + 3 :=
  even_power j 0 (by omega)

private theorem power_odd (j x : ℕ) (hmin : 1 ≤ x) (hmax : x ≤ 4 * j + 1)
    (hparity : x % 2 = 1) :
    iterate (penultimateNetInv (4 * j + 4)) (4 * j + 4) x =
      if 4 < x then x - 4 else if x = 3 then 4 * j + 1 else if j = 0 then 1 else 4 * j - 1 := by
  let i := (4 * j + 1 - x) / 2
  have hi : i < 2 * j + 1 := by dsimp [i]; omega
  have he : oddAt j i = x := by unfold oddAt i; omega
  conv_lhs => rw [← he, odd_power j i hi]
  unfold oddAt i
  by_cases h : 4 < x
  · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right h]
    by_cases hx : x = 3
    · rw [ite_eq_left hx, show (4 * j + 1 - x) / 2 + 2 = 2 * j + 1 by omega, Nat.mod_self]
      omega
    · rw [ite_eq_right hx]
      by_cases hj : j = 0
      · simp [hj, Nat.mod_one]
      · rw [ite_eq_right hj, show (4 * j + 1 - x) / 2 + 2 = 1 + (2 * j + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega

private def advanceZero (j x : ℕ) : ℕ :=
  if x = 1 then 4 * j + 3
  else if x = 2 then 4 * j + 4
  else if x % 2 = 1 then 4 * j + 5 - x
  else if x < 4 * j + 2 then 4 * j + 1 - x
  else if x = 4 * j + 2 then 4 * j + 1
  else if j = 0 then 1 else 4 * j - 1

private theorem step_zero (j x : ℕ) (hx : 1 ≤ x) (hxn : x ≤ 4 * j + 4) :
    topStep (4 * j + 4) x = advanceZero j x := by
  unfold advanceZero
  have hn : 4 * j + 4 ≠ 2 := by omega
  have hm : (4 * j + 4) % 4 = 0 := by omega
  have hbound : ¬ (x = 0 ∨ 4 * j + 4 < x) := by omega
  simp only [topStep, targetState, hn, hm, hbound, ite_false, true_and]
  by_cases h1 : x = 1
  · simp only [h1, ite_true]
    simpa only [show 4 * j + 4 - 1 = 4 * j + 3 by omega] using power_penultimate j
  · simp only [h1, ite_false]
    by_cases h2 : x = 2
    · simpa only [h2, ite_true] using power_top j
    · simp only [h2, ite_false]
      by_cases hodd : x % 2 = 1
      · rw [ite_eq_left hodd, power_even j _ (by omega) (by omega) (by omega)]
      · rw [ite_eq_right hodd, power_odd j _ (by omega) (by omega) (by omega)]
        repeat first | omega | split

private theorem zero_bounds (j i : ℕ) (_hi : i < 4 * j + 4) :
    1 ≤ residueZeroAt (4 * j + 4) i ∧ residueZeroAt (4 * j + 4) i ≤ 4 * j + 4 := by
  simp only [residueZeroAt, show (4 * j + 4 - 4) / 4 = j by omega]
  repeat first | omega | split

private theorem early_value (j i : ℕ) (hlo : 0 < i) (hhi : i ≤ 2 * j) :
    residueZeroAt (4 * j + 4) i =
      if i % 2 = 1 then 4 * j + 3 - 4 * ((i + 1) / 2) else 4 * ((i + 1) / 2) + 2 := by
  unfold residueZeroAt
  dsimp only
  rw [show (4 * j + 4 - 4) / 4 = j by omega,
    ite_eq_right (by omega : i ≠ 0), ite_eq_left hhi]
  split <;> omega

private theorem late_value (j i : ℕ) (hlo : 2 * j < i) (hhi : i ≤ 4 * j) :
    residueZeroAt (4 * j + 4) i =
      if i % 2 = 1 then 4 * j + 1 - 4 * ((i - (2 * j + 1)) / 2)
      else 4 * ((i - (2 * j + 1)) / 2) + 4 := by
  unfold residueZeroAt
  dsimp only
  rw [show (4 * j + 4 - 4) / 4 = j by omega,
    ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : ¬ i ≤ 2 * j), ite_eq_left hhi]
  split <;> omega

private theorem tail_value (j i : ℕ) (hlo : 4 * j < i) :
    residueZeroAt (4 * j + 4) i =
      if i = 4 * j + 1 then 1 else if i = 4 * j + 2 then 4 * j + 3 else 2 := by
  unfold residueZeroAt
  dsimp only
  rw [show (4 * j + 4 - 4) / 4 = j by omega, ite_eq_right (by omega : i ≠ 0),
    ite_eq_right (by omega : ¬ i ≤ 2 * j), ite_eq_right (by omega : ¬ i ≤ 4 * j)]
  repeat first | omega | split

private theorem zero_advance (j i : ℕ) (hi : i + 1 < 4 * j + 4) :
    advanceZero j (residueZeroAt (4 * j + 4) i) = residueZeroAt (4 * j + 4) (i + 1) := by
  by_cases hzero : i = 0
  · subst i
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    · rw [show residueZeroAt (4 * j + 4) 0 = 4 * j + 4 by simp [residueZeroAt],
        early_value j _ (by omega) (by omega)]
      unfold advanceZero
      repeat first | omega | split
  · by_cases hearly : i + 1 ≤ 2 * j
    · rw [early_value j i (by omega) (by omega), early_value j (i + 1) (by omega) hearly]
      unfold advanceZero
      repeat first | omega | split
    · by_cases hmiddle : i = 2 * j
      · rw [early_value j i (by omega) (by omega), late_value j (i + 1) (by omega) (by omega)]
        unfold advanceZero
        repeat first | omega | split
      · by_cases hlate : i + 1 ≤ 4 * j
        · rw [late_value j i (by omega) (by omega), late_value j (i + 1) (by omega) hlate]
          unfold advanceZero
          repeat first | omega | split
        · by_cases hlast : i = 4 * j
          · rw [late_value j i (by omega) (by omega), tail_value j (i + 1) (by omega)]
            unfold advanceZero
            repeat first | omega | split
          · rw [tail_value j i (by omega), tail_value j (i + 1) (by omega)]
            unfold advanceZero
            repeat first | omega | split

private theorem zero_wrap (j i : ℕ) (hi : i = 4 * j + 3) :
    advanceZero j (residueZeroAt (4 * j + 4) i) = residueZeroAt (4 * j + 4) 0 := by
  simp only [residueZeroAt, show (4 * j + 4 - 4) / 4 = j by omega, ite_true, advanceZero]
  repeat first | omega | split

private theorem zero_step_orbit (j i : ℕ) (hi : i < 4 * j + 4) :
    topStep (4 * j + 4) (residueZeroAt (4 * j + 4) i) =
      residueZeroAt (4 * j + 4) ((i + 1) % (4 * j + 4)) := by
  have hb := zero_bounds j i hi
  rw [step_zero j _ hb.1 hb.2]
  by_cases h : i + 1 < 4 * j + 4
  · rw [Nat.mod_eq_of_lt h]
    exact zero_advance j i h
  · rw [show i + 1 = 4 * j + 4 by omega, Nat.mod_self]
    exact zero_wrap j i (by omega)

theorem zero_case (j : ℕ) :
    (∀ i < 4 * j + 4, closedAt (4 * j + 4) i =
      iterate (topStep (4 * j + 4)) i (4 * j + 4)) ∧
    iterate (topStep (4 * j + 4)) (4 * j + 4) (4 * j + 4) = 4 * j + 4 ∧
    List.Perm ((List.range (4 * j + 4)).map (closedAt (4 * j + 4)))
      ((List.range (4 * j + 4)).map Nat.succ) := by
  have hclosed : closedAt (4 * j + 4) = residueZeroAt (4 * j + 4) := by
    funext i
    unfold closedAt
    rw [ite_eq_right (by omega : 4 * j + 4 ≠ 2),
      ite_eq_left (by omega : (4 * j + 4) % 4 = 0)]
  rw [hclosed]
  refine orbit_case _ _ (by omega) (zero_step_orbit j) ?_ ?_ ?_
  · exact zero_bounds j
  · simp [residueZeroAt]
  · intro i hi h
    simp only [residueZeroAt, show (4 * j + 4 - 4) / 4 = j by omega] at h
    repeat first | omega | split at h

end RussoParking
