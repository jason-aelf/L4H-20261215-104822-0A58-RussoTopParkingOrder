import RussoParking.Bridge

namespace RussoParking

theorem iterate_fixed (f : ℕ → ℕ) {x : ℕ} (hx : f x = x) (i : ℕ) :
    iterate f i x = x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate, ih, hx]

theorem iterate_cycle (f values : ℕ → ℕ) {period : ℕ} (hperiod : 0 < period)
    (hstep : ∀ i < period, f (values i) = values ((i + 1) % period)) (j k : ℕ) :
    iterate f k (values (j % period)) = values ((j + k) % period) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate, ih, hstep _ (Nat.mod_lt _ hperiod), Nat.mod_add_mod, Nat.add_assoc]

theorem step_of_advance (step read : ℕ → ℕ) (n start : ℕ) (hpos : 0 < n)
    (hs : ∀ i < n, step (read i) = read ((i + 1) % n)) (hstart : read (start % n) = n)
    (i : ℕ) : iterate step i n = read ((i + start) % n) := by
  calc
    iterate step i n = iterate step i (read (start % n)) := congrArg (iterate step i) hstart.symm
    _ = read ((start + i) % n) := iterate_cycle step read hpos hs start i
    _ = _ := by rw [Nat.add_comm]

theorem two_case :
    (∀ i < 2, closedAt 2 i = iterate (topStep 2) i 2) ∧
      iterate (topStep 2) 2 2 = 2 ∧
      List.Perm ((List.range 2).map (closedAt 2)) ((List.range 2).map Nat.succ) := by
  refine ⟨?_, rfl, by decide⟩
  intro i hi
  interval_cases i <;> rfl

theorem orbit_perm (step read : ℕ → ℕ) {n start : ℕ} (hn : 0 < n)
    (hs : ∀ i < n, step (read i) = read ((i + 1) % n))
    (hbound : ∀ i < n, 1 ≤ read i ∧ read i ≤ n) (hstart : start < n)
    (hvalue : read start = n) (hunique : ∀ i < n, read i = n → i = start) :
    List.Perm ((List.range n).map read) ((List.range n).map Nat.succ) := by
  have hinj : ∀ i < n, ∀ j < n, read i = read j → i = j := by
    intro i hi j hj h
    let k := n + start - i
    have hperiod : (i + k) % n = start := by
      rw [show i + k = start + n by unfold k; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hstart]
    have h' := congrArg (iterate step k) h
    conv at h' =>
      lhs
      rw [← Nat.mod_eq_of_lt hi, iterate_cycle _ _ hn hs, hperiod, hvalue]
    conv at h' =>
      rhs
      rw [← Nat.mod_eq_of_lt hj, iterate_cycle _ _ hn hs]
    have hjk := hunique _ (Nat.mod_lt _ hn) h'.symm
    have he : i + k ≡ j + k [MOD n] := hperiod.trans hjk.symm
    have he' := Nat.ModEq.add_right_cancel' k he
    unfold Nat.ModEq at he'
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he'
  have hd : ((List.range n).map read).Nodup := by
    apply (List.nodup_map_iff_inj_on List.nodup_range).2
    intro i hi j hj h
    exact hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) h
  have hsub : (List.range n).map read ⊆ (List.range n).map Nat.succ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hb := hbound i (List.mem_range.mp hi)
    exact List.mem_map.mpr ⟨read i - 1, List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨l, hperm, hlist⟩ := hd.subperm hsub
  have hl := hperm.length_eq
  rw [List.length_map, List.length_range] at hl
  have he := hlist.eq_of_length (by simpa using hl)
  rw [he] at hperm
  exact hperm.symm

theorem orbit_case (step read : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (hs : ∀ i < n, step (read i) = read ((i + 1) % n))
    (hbound : ∀ i < n, 1 ≤ read i ∧ read i ≤ n)
    (hstart : read 0 = n) (hunique : ∀ i < n, read i = n → i = 0) :
    (∀ i < n, read i = iterate step i n) ∧ iterate step n n = n ∧
      List.Perm ((List.range n).map read) ((List.range n).map Nat.succ) := by
  have h := step_of_advance step read n 0 hn hs (by simpa using hstart)
  refine ⟨?_, ?_, orbit_perm step read hn hs hbound hn hstart hunique⟩
  · intro i hi
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hi] using (h i).symm
  · simpa only [Nat.add_zero, Nat.mod_self, hstart] using h n

theorem rotated_case (step read : ℕ → ℕ) {n start : ℕ} (hn : 0 < n)
    (hs : ∀ i < n, step (read i) = read ((i + 1) % n))
    (hbound : ∀ i < n, 1 ≤ read i ∧ read i ≤ n) (hstart : start < n)
    (hvalue : read start = n) (hunique : ∀ i < n, read i = n → i = start) :
    let rotated := fun i => read ((i + start) % n)
    (∀ i < n, rotated i = iterate step i n) ∧ iterate step n n = n ∧
      List.Perm ((List.range n).map rotated) ((List.range n).map Nat.succ) := by
  apply orbit_case _ _ hn
  · intro i _
    rw [hs _ (Nat.mod_lt _ hn), Nat.mod_add_mod, Nat.mod_add_mod]
    congr 2
    omega
  · intro i _
    exact hbound _ (Nat.mod_lt _ hn)
  · simpa only [Nat.zero_add, Nat.mod_eq_of_lt hstart] using hvalue
  · intro i hi h
    have he := hunique _ (Nat.mod_lt _ hn) h
    have hc : i + start ≡ 0 + start [MOD n] := by
      unfold Nat.ModEq
      rwa [Nat.zero_add, Nat.mod_eq_of_lt hstart]
    have hc' := Nat.ModEq.add_right_cancel' start hc
    unfold Nat.ModEq at hc'
    simpa only [Nat.mod_eq_of_lt hi, Nat.zero_mod] using hc'

end RussoParking
