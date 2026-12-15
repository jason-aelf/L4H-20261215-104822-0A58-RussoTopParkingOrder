import Mathlib

/-!
Prepared statement for the first clause of Russo's §10 item 2.
Labels are the printed one-based natural numbers. The target below is a
proposition for a future theorem, and this file is a draft.
-/

/-- Apply a function the indicated number of times. -/
private def iterate (step : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | i + 1, x => step (iterate step i x)

/-- Inverse of the cyclic net through level n minus two, extended by identity. -/
private def cyclicLowerNetInv (n x : Nat) : Nat :=
  if x = 1 then n - 2
  else if 2 ≤ x ∧ x ≤ n - 2 then x - 1
  else x

/-- Predecessor in the cycle starting at the penultimate label, then following
Definition 22's penultimate parking order. -/
private def penultimateCycleInv (n x : Nat) : Nat :=
  if x = 1 then n - 1
  else if n % 4 = 0 then
    if 2 ≤ x ∧ x ≤ n - 1 then x - 1 else x
  else
    let m := (n - 2) / 2
    if x = n - 1 then m + 1
    else if 2 ≤ x ∧ x ≤ m then x - 1
    else if x = 2 * m then m
    else if m + 1 ≤ x ∧ x < 2 * m then x + 1
    else x

/-- Theorem 18(b) gives the actual lower net as the cyclic lower net to the
power n minus one, composed with the penultimate parking cycle. The cyclic
lower net has order n minus two, so only one copy remains. -/
private def penultimateNetInv (n x : Nat) : Nat :=
  penultimateCycleInv n (cyclicLowerNetInv n x)

/-- The inverse array of Proposition 21 for even sizes. -/
private def targetState (n x : Nat) : Nat :=
  if x = 0 ∨ n < x then x
  else if n % 4 = 0 ∧ x = 1 then n - 1
  else if n % 4 = 0 ∧ x = 2 then n
  else n + 1 - x

/-- Definition 22's product, with the cyclic swap at size two. -/
private def topStep (n x : Nat) : Nat :=
  if n = 2 then targetState n x
  else iterate (penultimateNetInv n) n (targetState n x)

/-- Theorem 23(b)'s list starting at the top label, indexed by round. -/
private def residueZeroAt (n i : Nat) : Nat :=
  let count := (n - 4) / 4
  if i = 0 then n
  else if i ≤ 2 * count then
    let j := (i + 1) / 2
    if i % 2 = 1 then n - 1 - 4 * j else 4 * j + 2
  else if i ≤ 4 * count then
    let j := (i - (2 * count + 1)) / 2
    if i % 2 = 1 then n - 3 - 4 * j else 4 * j + 4
  else if i = 4 * count + 1 then 1
  else if i = 4 * count + 2 then n - 1
  else 2

/-- Label at an index in the penultimate net's support cycle for the
residue-two case, starting at n minus one. -/
private def supportAt (a j : Nat) : Nat :=
  if j = 0 then 4 * a + 1
  else if j ≤ a then 2 * j
  else 2 * (j - a) - 1

/-- The expanded first-return list, before moving the top label to the front. -/
private def expandedAt (a k : Nat) : Nat :=
  if k = 0 then 4 * a + 1
  else if k < 2 * a + 1 then
    let x := supportAt a (2 * ((k - 1) / 2) + 3)
    if k % 2 = 1 then x else 4 * a + 3 - x
  else if k = 2 * a + 1 then 2
  else
    let x := supportAt a (2 * ((k - (2 * a + 2)) / 2) + 2)
    if k % 2 = 0 then x else 4 * a + 3 - x

/-- Closed value at a round, including the initial top label at round zero. -/
private def closedAt (n i : Nat) : Nat :=
  if n = 2 then (if i = 0 then 2 else 1)
  else if n % 4 = 0 then residueZeroAt n i
  else
    let a := (n - 2) / 4
    let topIndex := if a % 2 = 0 then a else 3 * a + 2
    expandedAt a ((i + topIndex) % n)

/-- Proposed type of the settling theorem. Round-by-round equality specifies
the order, the return closes the cycle, and the list permutation ensures each
label occurs exactly once. The parking order comprises rounds one onward. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 2 ≤ n → n % 2 = 0 →
    (∀ i : Nat, i < n → closedAt n i = iterate (topStep n) i n) ∧
    iterate (topStep n) n n = n ∧
    List.Perm ((List.range n).map (closedAt n)) ((List.range n).map Nat.succ)
