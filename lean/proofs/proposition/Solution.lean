import Target

private def Mathar.nodes (i : ℕ) : ℚ := (i : ℚ) + 1

private noncomputable def Mathar.interpolant (n : ℕ) : Polynomial ℚ :=
  Lagrange.interpolate (Finset.range (n + 1)) Mathar.nodes
    (fun i => if i = 0 then 0 else 1)

private def Mathar.error (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.range n, ((j : ℚ) - 1 / 2) / (-((j : ℚ) + 1))

private theorem Mathar.eval_interpolant (n : ℕ) :
    (Mathar.interpolant n).eval ((n : ℚ) + 1 / 2) = 1 - Mathar.error n := by
  have zero_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have nodes_inj : Function.Injective Mathar.nodes := by
    intro i j h
    exact_mod_cast add_right_cancel (show (i : ℚ) + 1 = (j : ℚ) + 1 from h)
  have complement :
      Mathar.interpolant n =
        1 - Lagrange.basis (Finset.range (n + 1)) Mathar.nodes 0 := by
    rw [Mathar.interpolant, Lagrange.interpolate_apply]
    rw [← Finset.add_sum_erase _ _ zero_mem]
    simp only [ite_eq_left, map_zero, zero_mul, zero_add]
    trans ∑ i ∈ (Finset.range (n + 1)).erase 0,
      Lagrange.basis (Finset.range (n + 1)) Mathar.nodes i
    · apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1]
    · have h := Lagrange.sum_basis nodes_inj.injOn ⟨0, zero_mem⟩
      rw [← Finset.add_sum_erase _ _ zero_mem] at h
      exact eq_sub_of_add_eq (by simpa only [add_comm] using h)
  have shift :
      (Finset.range (n + 1)).erase 0 = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext i
    cases i <;> simp [Finset.mem_erase, Finset.mem_map, Finset.mem_range]
  rw [complement, Polynomial.eval_sub, Polynomial.eval_one]
  congr 1
  rw [Lagrange.basis, Polynomial.eval_prod, shift, Finset.prod_map, Mathar.error]
  simp only [Function.Embedding.coeFn_mk, Lagrange.basisDivisor, Mathar.nodes,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Nat.cast_zero, zero_add, Nat.cast_succ]
  calc
    _ = ∏ j ∈ Finset.range n,
        (((n - 1 - j : ℕ) : ℚ) - 1 / 2) * (-((j : ℚ) + 1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hle : 1 + j ≤ n := by omega
      rw [mul_comm, show n - 1 - j = n - (1 + j) by omega, Nat.cast_sub hle, Nat.cast_add]
      push_cast
      have numerator :
          (n : ℚ) + 1 / 2 - ((j : ℚ) + 1 + 1) =
            (n : ℚ) - (1 + (j : ℚ)) - 1 / 2 := by ring
      have denominator : 1 - ((j : ℚ) + 1 + 1) = -((j : ℚ) + 1) := by ring
      rw [numerator, denominator]
    _ = _ := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib]
      rw [Finset.prod_range_reflect (fun j : ℕ => (j : ℚ) - 1 * (2 : ℚ)⁻¹) n]

private def Mathar.scaledError (n : ℕ) : ℚ := 4 ^ n / 2 * Mathar.error n

private theorem Mathar.scaledError_succ (n : ℕ) :
    ((n : ℚ) + 1) * Mathar.scaledError (n + 1) =
      (2 - 4 * (n : ℚ)) * Mathar.scaledError n := by
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  unfold Mathar.scaledError
  rw [Mathar.error, Finset.prod_range_succ, pow_succ]
  change ((n : ℚ) + 1) *
      (4 ^ n * 4 / 2 * (Mathar.error n * (((n : ℚ) - 1 / 2) / (-((n : ℚ) + 1))))) =
    (2 - 4 * (n : ℚ)) * (4 ^ n / 2 * Mathar.error n)
  field_simp
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hn' : n - 3 + 3 = n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, hn'.symm⟩
  change ((m + 3 : ℕ) : ℚ) *
      (4 ^ (m + 3) / 2 * (Mathar.interpolant (m + 3)).eval (((m + 3 : ℕ) : ℚ) + 1 / 2))
    + 2 * (-2 * ((m + 3 : ℕ) : ℚ) + 1) *
      (4 ^ (m + 2) / 2 * (Mathar.interpolant (m + 2)).eval (((m + 2 : ℕ) : ℚ) + 1 / 2))
    + 16 * (-((m + 3 : ℕ) : ℚ) + 3) *
      (4 ^ (m + 1) / 2 * (Mathar.interpolant (m + 1)).eval (((m + 1 : ℕ) : ℚ) + 1 / 2))
    + 32 * (2 * ((m + 3 : ℕ) : ℚ) - 7) *
      (4 ^ m / 2 * (Mathar.interpolant m).eval ((m : ℚ) + 1 / 2)) = 0
  have scaledError_eq (k : ℕ) : 4 ^ k / 2 * Mathar.error k = Mathar.scaledError k := rfl
  simp_rw [Mathar.eval_interpolant, mul_sub, mul_one, scaledError_eq]
  have step0 := Mathar.scaledError_succ m
  have step1 := Mathar.scaledError_succ (m + 1)
  have step2 := Mathar.scaledError_succ (m + 2)
  push_cast at step1 step2 ⊢
  simp only [pow_succ] at *
  linear_combination -step2 + 8 * step1 - 16 * step0
