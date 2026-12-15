import RussoParking.Orbit

namespace RussoParking

private def size (a : ℕ) := 4 * a + 2
private def period (a : ℕ) := 2 * a + 2
private def reflect (a x : ℕ) := 4 * a + 3 - x

private theorem iterate_shift (f values : ℕ → ℕ) {p : ℕ} (hp : 0 < p) (d : ℕ)
    (hstep : ∀ i < p, f (values i) = values ((i + d) % p)) (j k : ℕ) :
    iterate f k (values (j % p)) = values ((j + k * d) % p) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate, ih, hstep _ (Nat.mod_lt _ hp), Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

private theorem cyclic_lower (a x : ℕ) :
    cyclicLowerNetInv (size a) x =
      if x = 1 then 4 * a else if 2 ≤ x ∧ x ≤ 4 * a then x - 1 else x := by
  simp only [cyclicLowerNetInv, size, show 4 * a + 2 - 2 = 4 * a by omega]

private theorem net_two (a x : ℕ) (ha : 0 < a) :
    penultimateNetInv (size a) x =
      if x = 1 then 2 * a else if x = 2 then 4 * a + 1
      else if x = 4 * a + 1 then 2 * a + 1
      else if 3 ≤ x ∧ x ≤ 2 * a + 1 then x - 2 else x := by
  have hm : (4 * a + 2) % 4 ≠ 0 := by omega
  have hm' : (4 * a + 2 - 2) / 2 = 2 * a := by omega
  unfold penultimateNetInv
  rw [cyclic_lower]
  by_cases h1 : x = 1
  · rw [ite_eq_left h1]
    simp only [penultimateCycleInv, hm, hm', ite_false, size]
    repeat first | omega | split
  · rw [ite_eq_right h1]
    by_cases hmid : 2 ≤ x ∧ x ≤ 4 * a
    · rw [ite_eq_left hmid]
      simp only [penultimateCycleInv, hm, hm', ite_false, size]
      repeat first | omega | split
    · rw [ite_eq_right hmid]
      simp only [penultimateCycleInv, hm, hm', ite_false, size]
      repeat first | omega | split

private theorem support_move (a i : ℕ) (ha : 0 < a) (hi : i < period a) :
    penultimateNetInv (size a) (supportAt a i) =
      supportAt a ((i + (period a - 1)) % period a) := by
  rw [net_two a _ ha]
  by_cases hz : i = 0
  · simp only [hz, Nat.zero_add]
    have hmod : (period a - 1) % period a = 2 * a + 1 := by
      unfold period
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hmod]
    simp only [supportAt, ite_true]
    repeat first | omega | split
  · have hmod : (i + (period a - 1)) % period a = i - 1 := by
      rw [show i + (period a - 1) = (i - 1) + period a by unfold period; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    unfold supportAt period at *
    rw [ite_eq_right hz]
    repeat first | omega | split

private theorem support_power (a i : ℕ) (ha : 0 < a) (hi : i < period a) :
    iterate (penultimateNetInv (size a)) (size a) (supportAt a i) =
      supportAt a ((i + 2) % period a) := by
  have hpos : 0 < period a := by unfold period; omega
  nth_rw 1 [← Nat.mod_eq_of_lt hi]
  rw [iterate_shift _ _ hpos _ (fun j hj => support_move a j ha hj)]
  have hm : size a * (period a - 1) = 2 + 4 * a * period a := by
    unfold size period
    rw [show 2 * a + 2 - 1 = 2 * a + 1 by omega]
    ring
  rw [hm, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

private theorem power_outside (a x : ℕ) (ha : 0 < a) (hlo : 2 * a + 1 < x)
    (hne : x ≠ 4 * a + 1) :
    iterate (penultimateNetInv (size a)) (size a) x = x := by
  apply iterate_fixed
  rw [net_two a _ ha]
  repeat first | omega | split

private theorem step_two (a x : ℕ) (ha : 0 < a) (hx : 1 ≤ x) (hxn : x ≤ size a) :
    topStep (size a) x = iterate (penultimateNetInv (size a)) (size a) (reflect a x) := by
  have hm : (4 * a + 2) % 4 ≠ 0 := by omega
  have hbound : ¬ (x = 0 ∨ 4 * a + 2 < x) := by unfold size at hxn; omega
  have hn : 4 * a + 2 ≠ 2 := by omega
  simp only [topStep, targetState, hn, hm, hbound, ite_false, false_and, reflect, size]

private theorem support_bounds (a i : ℕ) (hi : i < period a) :
    1 ≤ supportAt a i ∧ supportAt a i ≤ size a := by
  unfold supportAt size period at *
  repeat first | omega | split

private theorem support_interior (a i : ℕ) (hi : i < period a) (hip : 2 ≤ i) :
    supportAt a i ≤ 2 * a + 1 ∧ supportAt a i ≠ 2 := by
  unfold supportAt period at *
  repeat first | omega | split

private theorem reflect_twice (a x : ℕ) (hx : x ≤ size a) :
    reflect a (reflect a x) = x := by
  unfold reflect size at *
  omega

private theorem step_support (a i : ℕ) (ha : 0 < a) (hi : i < period a) (hip : 2 ≤ i) :
    topStep (size a) (supportAt a i) = reflect a (supportAt a i) := by
  obtain ⟨hlo, hhi⟩ := support_bounds a i hi
  obtain ⟨hm, hne⟩ := support_interior a i hi hip
  rw [step_two a _ ha hlo hhi, power_outside a _ ha]
  all_goals unfold reflect; omega

private theorem step_reflected (a i : ℕ) (ha : 0 < a) (hi : i < period a) :
    topStep (size a) (reflect a (supportAt a i)) = supportAt a ((i + 2) % period a) := by
  obtain ⟨hlo, hhi⟩ := support_bounds a i hi
  rw [step_two a _ ha, reflect_twice a _ hhi, support_power a i ha hi]
  all_goals unfold reflect size at *; omega

private theorem first_value (a : ℕ) : expandedAt a 0 = supportAt a 0 := rfl

private theorem middle_value (a : ℕ) (ha : 0 < a) :
    expandedAt a (2 * a + 1) = supportAt a 1 := by
  unfold expandedAt supportAt
  repeat first | omega | split

private theorem early_support (a t : ℕ) (ht : t < a) :
    expandedAt a (2 * t + 1) = supportAt a (2 * t + 3) := by
  unfold expandedAt
  rw [ite_eq_right (by omega : 2 * t + 1 ≠ 0), ite_eq_left (by omega : 2 * t + 1 < 2 * a + 1),
    ite_eq_left (by omega : (2 * t + 1) % 2 = 1), show (2 * t + 1 - 1) / 2 = t by omega]

private theorem early_reflect (a t : ℕ) (ht : t < a) :
    expandedAt a (2 * t + 2) = reflect a (supportAt a (2 * t + 3)) := by
  unfold expandedAt reflect
  rw [ite_eq_right (by omega : 2 * t + 2 ≠ 0), ite_eq_left (by omega : 2 * t + 2 < 2 * a + 1),
    ite_eq_right (by omega : (2 * t + 2) % 2 ≠ 1), show (2 * t + 2 - 1) / 2 = t by omega]

private theorem late_support (a t : ℕ) :
    expandedAt a (2 * a + 2 + 2 * t) = supportAt a (2 * t + 2) := by
  unfold expandedAt
  rw [ite_eq_right (by omega : 2 * a + 2 + 2 * t ≠ 0),
    ite_eq_right (by omega : ¬ (2 * a + 2 + 2 * t < 2 * a + 1)),
    ite_eq_right (by omega : 2 * a + 2 + 2 * t ≠ 2 * a + 1),
    ite_eq_left (by omega : (2 * a + 2 + 2 * t) % 2 = 0),
    show (2 * a + 2 + 2 * t - (2 * a + 2)) / 2 = t by omega]

private theorem late_reflect (a t : ℕ) :
    expandedAt a (2 * a + 3 + 2 * t) = reflect a (supportAt a (2 * t + 2)) := by
  unfold expandedAt reflect
  rw [ite_eq_right (by omega : 2 * a + 3 + 2 * t ≠ 0),
    ite_eq_right (by omega : ¬ (2 * a + 3 + 2 * t < 2 * a + 1)),
    ite_eq_right (by omega : 2 * a + 3 + 2 * t ≠ 2 * a + 1),
    ite_eq_right (by omega : (2 * a + 3 + 2 * t) % 2 ≠ 0),
    show (2 * a + 3 + 2 * t - (2 * a + 2)) / 2 = t by omega]

private theorem step_first (a : ℕ) (ha : 0 < a) :
    topStep (size a) (supportAt a 0) = supportAt a 3 := by
  have hp : 3 < period a := by unfold period; omega
  have he : reflect a (supportAt a 0) = supportAt a 1 := by
    unfold reflect supportAt
    repeat first | omega | split
  obtain ⟨hlo, hhi⟩ := support_bounds a 0 (by unfold period; omega)
  rw [step_two a _ ha hlo hhi, he, support_power a 1 ha (by unfold period; omega)]
  norm_num [Nat.mod_eq_of_lt hp]

private theorem step_middle (a : ℕ) (ha : 0 < a) :
    topStep (size a) (supportAt a 1) = supportAt a 2 := by
  have hp : 2 < period a := by unfold period; omega
  have he : reflect a (supportAt a 1) = supportAt a 0 := by
    unfold reflect supportAt
    repeat first | omega | split
  obtain ⟨hlo, hhi⟩ := support_bounds a 1 (by unfold period; omega)
  rw [step_two a _ ha hlo hhi, he, support_power a 0 ha (by unfold period; omega)]
  norm_num [Nat.mod_eq_of_lt hp]

private theorem two_step_orbit (a i : ℕ) (ha : 0 < a) (hi : i < size a) :
    topStep (size a) (expandedAt a i) = expandedAt a ((i + 1) % size a) := by
  have hi' : i < 4 * a + 2 := hi
  rcases Nat.eq_zero_or_pos i with rfl | hip
  · rw [first_value, step_first a ha, Nat.mod_eq_of_lt (by unfold size; omega)]
    exact (early_support a 0 ha).symm
  · by_cases hearly : i < 2 * a + 1
    · rw [Nat.mod_eq_of_lt (by unfold size; omega)]
      by_cases hodd : i % 2 = 1
      · let t := i / 2
        have ht : t < a := by dsimp [t]; omega
        have he : i = 2 * t + 1 := by dsimp [t]; omega
        rw [he, early_support a t ht, show 2 * t + 1 + 1 = 2 * t + 2 by omega,
          early_reflect a t ht, step_support a _ ha (by unfold period; omega) (by omega)]
      · let t := (i - 2) / 2
        have ht : t < a := by dsimp [t]; omega
        have he : i = 2 * t + 2 := by dsimp [t]; omega
        rw [he, early_reflect a t ht, step_reflected a _ ha (by unfold period; omega)]
        by_cases hlast : t + 1 = a
        · rw [show 2 * t + 3 + 2 = 1 + period a by unfold period; omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by unfold period; omega),
            show 2 * t + 2 + 1 = 2 * a + 1 by omega, middle_value a ha]
        · rw [Nat.mod_eq_of_lt (by unfold period; omega),
            show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by omega,
            early_support a (t + 1) (by omega)]
    · by_cases hmid : i = 2 * a + 1
      · rw [hmid, middle_value a ha, step_middle a ha, Nat.mod_eq_of_lt (by unfold size; omega)]
        exact (late_support a 0).symm
      · by_cases heven : i % 2 = 0
        · let t := (i - (2 * a + 2)) / 2
          have ht : t < a := by dsimp [t]; omega
          have he : i = 2 * a + 2 + 2 * t := by dsimp [t]; omega
          rw [he, late_support a t, Nat.mod_eq_of_lt (by unfold size; omega),
            show 2 * a + 2 + 2 * t + 1 = 2 * a + 3 + 2 * t by omega, late_reflect a t,
            step_support a _ ha (by unfold period; omega) (by omega)]
        · let t := (i - (2 * a + 3)) / 2
          have ht : t < a := by dsimp [t]; omega
          have he : i = 2 * a + 3 + 2 * t := by dsimp [t]; omega
          rw [he, late_reflect a t, step_reflected a _ ha (by unfold period; omega)]
          by_cases hlast : t + 1 = a
          · rw [show 2 * t + 2 + 2 = period a by unfold period; omega, Nat.mod_self,
              show 2 * a + 3 + 2 * t + 1 = size a by unfold size; omega, Nat.mod_self,
              first_value]
          · rw [Nat.mod_eq_of_lt (by unfold period; omega), Nat.mod_eq_of_lt (by unfold size; omega),
              show 2 * a + 3 + 2 * t + 1 = 2 * a + 2 + 2 * (t + 1) by omega,
              late_support a (t + 1)]
            congr 1

private def start (a : ℕ) := if a % 2 = 0 then a else 3 * a + 2

private theorem two_start_index (a : ℕ) (ha : 0 < a) : start a < size a := by
  unfold start size
  split <;> omega

private theorem two_start_value (a : ℕ) (ha : 0 < a) : expandedAt a (start a) = size a := by
  simp only [start, expandedAt, supportAt, size]
  repeat first | omega | split

private theorem two_unique_top (a i : ℕ) (ha : 0 < a) (hi : i < size a)
    (h : expandedAt a i = size a) : i = start a := by
  simp only [expandedAt, supportAt, size] at h
  unfold size at hi
  unfold start
  repeat first | omega | split at h | split

private theorem two_bounds (a i : ℕ) (ha : 0 < a) (hi : i < size a) :
    1 ≤ expandedAt a i ∧ expandedAt a i ≤ size a := by
  simp only [expandedAt, supportAt, size] at *
  repeat first | omega | split

theorem two_residue_case (a : ℕ) (ha : 0 < a) :
    (∀ i < 4 * a + 2, closedAt (4 * a + 2) i =
      iterate (topStep (4 * a + 2)) i (4 * a + 2)) ∧
    iterate (topStep (4 * a + 2)) (4 * a + 2) (4 * a + 2) = 4 * a + 2 ∧
    List.Perm ((List.range (4 * a + 2)).map (closedAt (4 * a + 2)))
      ((List.range (4 * a + 2)).map Nat.succ) := by
  have hclosed : closedAt (4 * a + 2) = fun i => expandedAt a ((i + start a) % size a) := by
    funext i
    unfold closedAt size start
    rw [ite_eq_right (by omega : 4 * a + 2 ≠ 2),
      ite_eq_right (by omega : (4 * a + 2) % 4 ≠ 0), show (4 * a + 2 - 2) / 4 = a by omega]
  rw [hclosed]
  exact rotated_case _ _ (show 0 < size a by unfold size; omega)
    (fun i hi => two_step_orbit a i ha hi) (fun i hi => two_bounds a i ha hi)
    (two_start_index a ha) (two_start_value a ha) (fun i hi h => two_unique_top a i ha hi h)

end RussoParking
