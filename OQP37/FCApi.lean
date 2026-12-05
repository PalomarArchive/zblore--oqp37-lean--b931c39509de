/-
Copyright 2026 The Formal Conjectures Authors.
Ported by Zayn Blore, 2026 (see NOTICE).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Conjectures Authors; ported by Zayn Blore
-/
module

public import OQP37.Defs

/-!
# Basic API for the definitions of Open Quantum Problem 37

The lemmas in this file, with their proofs, are ported from Google DeepMind's Formal Conjectures
file `FormalConjectures/OpenQuantumProblems/37.lean` (pull request #8562 by yooeonwoo, at commit
`8c59fe3a811445023292c980a4fd25bbcf628d89`), Copyright 2026 The Formal Conjectures Authors,
licensed under the Apache License, Version 2.0 (see `NOTICE`). The `category` attributes are
removed, and the auxiliary definitions `maxEntangled` and `swapMatrix` are carried along.

The main facts are the singular value formula `traceNorm_eq_sum_sqrt_eigenvalues`, the
comparison `traceNorm_sq_le_card_mul_hsNormSq` of the trace norm with the Hilbert–Schmidt norm,
the defining property `traceNorm_tensorId_le` of the diamond norm, and its value
`diamondNorm_transposeMap` on the transposition map.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

section TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace norm of the zero matrix is $0$. -/
@[simp]
lemma traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [traceNorm]

/-- The trace norm is nonnegative. -/
lemma traceNorm_nonneg (X : Matrix n n ℂ) : 0 ≤ traceNorm X :=
  (RCLike.nonneg_iff.mp (CFC.abs_nonneg X).posSemidef.trace_nonneg).1

/-- The trace norm is the trace of the absolute value `CFC.abs X`. -/
lemma traceNorm_eq_trace_abs (X : Matrix n n ℂ) : traceNorm X = (CFC.abs X).trace.re := rfl

/-- The trace norm is absolutely homogeneous: $\|c X\|_1 = |c| \, \|X\|_1$. -/
lemma traceNorm_smul (c : ℂ) (X : Matrix n n ℂ) : traceNorm (c • X) = ‖c‖ * traceNorm X := by
  simp [traceNorm_eq_trace_abs, CFC.abs_smul]

/-- On positive semidefinite matrices the trace norm is the trace. -/
lemma traceNorm_posSemidef {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    traceNorm X = X.trace.re := by
  rw [traceNorm_eq_trace_abs, CFC.abs_of_nonneg X hX.nonneg]

/-- A matrix with $U^\dagger U = 1$, i.e. a unitary matrix, has trace norm equal to the
dimension. -/
lemma traceNorm_of_conjTranspose_mul_self_eq_one {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    traceNorm U = Fintype.card n := by
  rw [traceNorm, hU, CFC.sqrt_one]
  simp

/-- The trace of the square root of a positive semidefinite matrix is the sum of the square
roots of its eigenvalues. -/
lemma trace_sqrt_eq_sum_sqrt_eigenvalues {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (CFC.sqrt A).trace = ∑ i, ((√(hA.1.eigenvalues i) : ℝ) : ℂ) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A, hA.1.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [trace_diagonal, max_eq_left (hA.eigenvalues_nonneg _)]

/-- The trace norm is the sum of the singular values, i.e. of the square roots of the
eigenvalues of $X^\dagger X$. -/
lemma traceNorm_eq_sum_sqrt_eigenvalues (X : Matrix n n ℂ) :
    traceNorm X = ∑ i, √((isHermitian_conjTranspose_mul_self X).eigenvalues i) := by
  rw [traceNorm, trace_sqrt_eq_sum_sqrt_eigenvalues (posSemidef_conjTranspose_mul_self X)]
  simp

/-- The squared **Hilbert–Schmidt norm** (Frobenius norm)
$\|X\|_2^2 = \operatorname{tr}(X^\dagger X)$. -/
def hsNormSq (X : Matrix n n ℂ) : ℝ :=
  (Xᴴ * X).trace.re

omit [DecidableEq n] in
/-- The squared Hilbert–Schmidt norm is the sum of the squared absolute values of the
entries. -/
lemma hsNormSq_eq_sum (X : Matrix n n ℂ) : hsNormSq X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp [hsNormSq, trace, mul_apply, Complex.conj_mul', ← Complex.ofReal_pow]

/-- The squared Hilbert–Schmidt norm is the sum of the eigenvalues of $X^\dagger X$, i.e. of
the squared singular values. -/
lemma hsNormSq_eq_sum_eigenvalues (X : Matrix n n ℂ) :
    hsNormSq X = ∑ i, (isHermitian_conjTranspose_mul_self X).eigenvalues i := by
  rw [hsNormSq, (isHermitian_conjTranspose_mul_self X).trace_eq_sum_eigenvalues]
  simp

/-- The Hilbert–Schmidt norm is dominated by the trace norm: $\|X\|_2 \le \|X\|_1$. -/
lemma hsNormSq_le_traceNorm_sq (X : Matrix n n ℂ) : hsNormSq X ≤ traceNorm X ^ 2 := by
  have hA := posSemidef_conjTranspose_mul_self X
  rw [traceNorm_eq_sum_sqrt_eigenvalues, hsNormSq_eq_sum_eigenvalues]
  calc ∑ i, hA.1.eigenvalues i = ∑ i, √(hA.1.eigenvalues i) ^ 2 := by
        simp only [Real.sq_sqrt (hA.eigenvalues_nonneg _)]
    _ ≤ (∑ i, √(hA.1.eigenvalues i)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Real.sqrt_nonneg _

/-- The trace norm is dominated by the Hilbert–Schmidt norm up to the square root of the
dimension: $\|X\|_1 \le \sqrt{n} \, \|X\|_2$. This is Lemma 2 of Cha and Lee. -/
lemma traceNorm_sq_le_card_mul_hsNormSq (X : Matrix n n ℂ) :
    traceNorm X ^ 2 ≤ Fintype.card n * hsNormSq X := by
  have hA := posSemidef_conjTranspose_mul_self X
  rw [traceNorm_eq_sum_sqrt_eigenvalues, hsNormSq_eq_sum_eigenvalues]
  calc (∑ i, √(hA.1.eigenvalues i)) ^ 2
      ≤ Fintype.card n * ∑ i, √(hA.1.eigenvalues i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i => √(hA.1.eigenvalues i))
    _ = Fintype.card n * ∑ i, hA.1.eigenvalues i := by
        simp only [Real.sq_sqrt (hA.eigenvalues_nonneg _)]

/-- The trace norm is definite: $\|X\|_1 = 0$ only for $X = 0$. -/
lemma traceNorm_eq_zero_iff {X : Matrix n n ℂ} : traceNorm X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ traceNorm_zero⟩
  have h1 := hsNormSq_le_traceNorm_sq X
  rw [h, zero_pow two_ne_zero] at h1
  have h2 : 0 ≤ (Xᴴ * X).trace := (posSemidef_conjTranspose_mul_self X).trace_nonneg
  refine trace_conjTranspose_mul_self_eq_zero_iff.mp (le_antisymm ?_ h2)
  rw [Complex.le_def] at h2 ⊢
  exact ⟨by simpa [hsNormSq] using h1, by simpa using h2.2.symm⟩

open scoped Matrix.Norms.Frobenius in
/-- Every linear map between matrix spaces is bounded with respect to the trace norm. -/
lemma exists_traceNorm_map_le (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ X, traceNorm (Ψ X) ≤ C * traceNorm X := by
  have hF (Y : Matrix n n ℂ) : ‖Y‖ ^ 2 = hsNormSq Y := by
    rw [hsNormSq_eq_sum, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp
  obtain ⟨C, hC, h⟩ :=
    SemilinearMapClass.bound_of_continuous Ψ Ψ.continuous_of_finiteDimensional
  refine ⟨√(Fintype.card n) * C, by positivity, fun X => ?_⟩
  have h1 : traceNorm (Ψ X) ≤ √(Fintype.card n) * ‖Ψ X‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (Ψ X)), ← Real.sqrt_mul (Nat.cast_nonneg _), hF]
    exact Real.le_sqrt_of_sq_le (traceNorm_sq_le_card_mul_hsNormSq _)
  have h2 : ‖X‖ ≤ traceNorm X := by
    rw [← Real.sqrt_sq (traceNorm_nonneg X), ← Real.sqrt_sq (norm_nonneg X), hF]
    exact Real.sqrt_le_sqrt (hsNormSq_le_traceNorm_sq X)
  calc traceNorm (Ψ X) ≤ √(Fintype.card n) * ‖Ψ X‖ := h1
    _ ≤ √(Fintype.card n) * (C * traceNorm X) := by gcongr; exact (h X).trans (by gcongr)
    _ = √(Fintype.card n) * C * traceNorm X := by ring

end TraceNorm

variable {d : ℕ}

/-- The entries of $(\Phi \otimes \mathrm{id}_m)(X)$. -/
@[simp]
lemma tensorId_apply (Φ : Superoperator d) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) (p q : Fin d × Fin m) :
    tensorId Φ m X p q = Φ (X.submatrix (·, p.2) (·, q.2)) p.1 q.1 := rfl

/-- $(\Psi \circ \Phi) \otimes \mathrm{id}_m =
(\Psi \otimes \mathrm{id}_m) \circ (\Phi \otimes \mathrm{id}_m)$. -/
lemma tensorId_comp (Ψ Φ : Superoperator d) (m : ℕ) :
    tensorId (Ψ ∘ₗ Φ) m = tensorId Ψ m ∘ₗ tensorId Φ m := by
  ext X p q
  rfl

/-- The value of the transposition map. -/
@[simp]
lemma transposeMap_apply (X : Matrix (Fin d) (Fin d) ℂ) : transposeMap d X = Xᵀ := rfl

/-- $\Theta \otimes \mathrm{id}_m$ is the partial transposition on the first tensor factor. -/
lemma tensorId_transposeMap_apply (m : ℕ) (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ)
    (p q : Fin d × Fin m) : tensorId (transposeMap d) m X p q = X (q.1, p.2) (p.1, q.2) := rfl

/-- Partial transposition preserves the Hilbert–Schmidt norm, because it only permutes the
entries. This is Lemma 3 of Cha and Lee. -/
lemma hsNormSq_tensorId_transposeMap (m : ℕ) (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    hsNormSq (tensorId (transposeMap d) m X) = hsNormSq X := by
  simp only [hsNormSq_eq_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun pq => ((pq.2.1, pq.1.2), (pq.1.1, pq.2.2)),
    fun pq => ((pq.2.1, pq.1.2), (pq.1.1, pq.2.2)), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- The unnormalized maximally entangled operator $|\Omega\rangle\langle\Omega|$ on
$\mathbb{C}^d \otimes \mathbb{C}^d$, where $|\Omega\rangle = \sum_i |i\rangle \otimes |i\rangle$. -/
def maxEntangled (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  vecMulVec (fun p => if p.1 = p.2 then 1 else 0) (star fun p => if p.1 = p.2 then 1 else 0)

/-- The swap operator $F$ on $\mathbb{C}^d \otimes \mathbb{C}^d$, with
$F (x \otimes y) = y \otimes x$. -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Equiv.Perm.permMatrix ℂ (Equiv.prodComm (Fin d) (Fin d))

/-- The maximally entangled operator is positive semidefinite. -/
lemma posSemidef_maxEntangled : (maxEntangled d).PosSemidef :=
  posSemidef_vecMulVec_self_star _

/-- $\| |\Omega\rangle\langle\Omega| \|_1 = d$. -/
lemma traceNorm_maxEntangled : traceNorm (maxEntangled d) = d := by
  rw [traceNorm_posSemidef posSemidef_maxEntangled]
  simp [maxEntangled, trace, vecMulVec_apply, Fintype.sum_prod_type]

/-- The entries of the swap operator. -/
lemma swapMatrix_apply (p q : Fin d × Fin d) :
    swapMatrix d p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  simp [swapMatrix, PEquiv.toMatrix_apply, Prod.ext_iff, and_comm]

/-- The partial transpose of the maximally entangled operator is the swap operator:
$(\Theta \otimes \mathrm{id})(|\Omega\rangle\langle\Omega|) = F$. -/
lemma tensorId_transposeMap_maxEntangled :
    tensorId (transposeMap d) d (maxEntangled d) = swapMatrix d := by
  ext p q
  simp [swapMatrix_apply, maxEntangled, vecMulVec_apply, eq_comm, ite_and]

/-- The swap operator is unitary, so $\|F\|_1 = d^2$. -/
lemma traceNorm_swapMatrix : traceNorm (swapMatrix d) = d * d := by
  rw [traceNorm_of_conjTranspose_mul_self_eq_one]
  · simp
  · rw [swapMatrix, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- The diamond norm is nonnegative. -/
lemma diamondNorm_nonneg (Φ : Superoperator d) : 0 ≤ diamondNorm Φ :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ traceNorm_nonneg _

/-- The set whose supremum defines the diamond norm is bounded above. -/
lemma bddAbove_diamondNorm (Φ : Superoperator d) :
    BddAbove {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      traceNorm X ≤ 1 ∧ traceNorm (tensorId Φ d X) = r} := by
  obtain ⟨C, hC, h⟩ := exists_traceNorm_map_le (tensorId Φ d)
  refine ⟨C, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (h X).trans (mul_le_of_le_one_right hC hX)

/-- The defining property of the diamond norm:
$\|(\Phi \otimes \mathrm{id}_d)(X)\|_1 \le \|\Phi\|_\diamond \, \|X\|_1$. -/
lemma traceNorm_tensorId_le (Φ : Superoperator d)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    traceNorm (tensorId Φ d X) ≤ diamondNorm Φ * traceNorm X := by
  obtain h | h := (traceNorm_nonneg X).eq_or_lt
  · simp [traceNorm_eq_zero_iff.mp h.symm]
  · have key := le_csSup (bddAbove_diamondNorm Φ)
      ⟨((traceNorm X)⁻¹ : ℂ) • X, by simp [traceNorm_smul, abs_of_pos h, h.ne'], rfl⟩
    rw [map_smul, traceNorm_smul] at key
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h] at key
    rwa [inv_mul_le_iff₀ h, mul_comm] at key

/-- A uniform bound on the unit ball of the trace norm bounds the diamond norm. -/
lemma diamondNorm_le_of_forall {Φ : Superoperator d} {c : ℝ}
    (h : ∀ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, traceNorm X ≤ 1 →
      traceNorm (tensorId Φ d X) ≤ c) : diamondNorm Φ ≤ c :=
  csSup_le ⟨_, 0, by simp, rfl⟩ fun _ ⟨X, hX, hr⟩ => hr ▸ h X hX

/-- $\|\Theta\|_\diamond \le d$, by comparing the trace norm with the Hilbert–Schmidt norm,
which partial transposition preserves. -/
lemma diamondNorm_transposeMap_le : diamondNorm (transposeMap d) ≤ d := by
  refine diamondNorm_le_of_forall fun X hX => ?_
  refine (sq_le_sq₀ (traceNorm_nonneg _) (Nat.cast_nonneg d)).mp ?_
  calc traceNorm (tensorId (transposeMap d) d X) ^ 2
      ≤ Fintype.card (Fin d × Fin d) * hsNormSq X := by
        rw [← hsNormSq_tensorId_transposeMap]
        exact traceNorm_sq_le_card_mul_hsNormSq _
    _ ≤ (d : ℝ) ^ 2 * 1 := by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]
        gcongr
        exact (hsNormSq_le_traceNorm_sq X).trans (pow_le_one₀ (traceNorm_nonneg X) hX)
    _ = (d : ℝ) ^ 2 := mul_one _

/-- $d \le \|\Theta\|_\diamond$: the maximally entangled operator has trace norm $d$ and its
partial transpose, the swap operator, has trace norm $d^2$. -/
lemma le_diamondNorm_transposeMap : (d : ℝ) ≤ diamondNorm (transposeMap d) := by
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · simpa using diamondNorm_nonneg (transposeMap 0)
  · have h := traceNorm_tensorId_le (transposeMap d) (maxEntangled d)
    rw [tensorId_transposeMap_maxEntangled, traceNorm_swapMatrix, traceNorm_maxEntangled] at h
    exact le_of_mul_le_mul_right h (Nat.cast_pos.mpr hd)

/-- The diamond norm of the transposition map is the dimension: $\|\Theta\|_\diamond = d$. -/
theorem diamondNorm_transposeMap : diamondNorm (transposeMap d) = d :=
  le_antisymm diamondNorm_transposeMap_le le_diamondNorm_transposeMap

end OpenQuantumProblem37
