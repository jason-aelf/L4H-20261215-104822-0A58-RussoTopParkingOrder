import RussoParking.Model

open RussoParking

theorem RussoParking.bridge {it : (ℕ → ℕ) → ℕ → ℕ → ℕ} {top atRound : ℕ → ℕ → ℕ}
    (h : Statement) (hi0 : ∀ f x, it f 0 x = x)
    (hiS : ∀ f i x, it f (i+1) x = f (it f i x))
    (htop : ∀ n x, top n x =
      if n = 2 then targetState n x else it (penultimateNetInv n) n (targetState n x))
    (hround : atRound = closedAt) :
    ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
      (∀ i < n, atRound n i = it (top n) i n) ∧ it (top n) n n = n ∧
      List.Perm ((List.range n).map (atRound n)) ((List.range n).map Nat.succ) := by
  have he : it = iterate := by
    funext f i x
    induction i with
    | zero => exact hi0 f x
    | succ i ih => rw [hiS, iterate, ih]
  have ht : top = topStep := by
    funext n x
    rw [htop, he, topStep]
  unfold Statement at h
  simpa only [he, ht, hround] using h
