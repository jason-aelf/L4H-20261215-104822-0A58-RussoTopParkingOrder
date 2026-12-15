import Target
import RussoParking.ResidueZero
import RussoParking.ResidueTwo

open RussoParking

private theorem frozen_bridge (h : Statement) : wishpool_target_prop := by
  unfold wishpool_target_prop
  apply bridge h
  · intro f x
    rfl
  · intro f i x
    rfl
  · intro n x
    rfl
  · rfl

theorem wishpool_solution : wishpool_target_prop := by
  apply frozen_bridge
  intro n hn hEven
  by_cases hTwo : n = 2
  · subst n
    exact two_case
  · by_cases hZero : n % 4 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j + 4 := ⟨(n - 4) / 4, by omega⟩
      exact zero_case j
    · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ n = 4 * a + 2 :=
        ⟨(n - 2) / 4, by omega, by omega⟩
      exact two_residue_case a ha
