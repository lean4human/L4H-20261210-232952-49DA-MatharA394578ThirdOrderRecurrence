import Mathlib

def wishpool_target_prop : Prop :=
  let p (n : ℕ) :=
    Lagrange.interpolate (Finset.range (n + 1)) (fun i : ℕ => (i : ℚ) + 1)
      (fun i => if i = 0 then 0 else 1)
  let a (n : ℕ) : ℚ :=
    (4 ^ n / 2) * (p n).eval ((n : ℚ) + 1 / 2)
  ∀ n : ℕ, 3 ≤ n →
    (n : ℚ) * a n
      + 2 * (-2 * (n : ℚ) + 1) * a (n - 1)
      + 16 * (-(n : ℚ) + 3) * a (n - 2)
      + 32 * (2 * (n : ℚ) - 7) * a (n - 3) = 0
