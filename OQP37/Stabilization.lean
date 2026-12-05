/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP37.TraceNorm

/-!
# Stabilization of the diamond norm

`traceNorm_tensorId_le_diamondNorm_mul` proves [Wat18, Theorem 3.46]: an ancilla of any dimension
`m` gives at most the diamond norm, `‖(Φ ⊗ id_m)(X)‖₁ ≤ ‖Φ‖⋄ ‖X‖₁`.

The proof reduces to rank-one matrices `x y†` (`traceNorm_map_le_of_vecMulVec`). By the Schmidt
decomposition (`exists_schmidt`) every vector `x` of `ℂ^d ⊗ ℂ^m` is `(1 ⊗ V) x'` for a
contraction `1 ⊗ V : ℂ^d ⊗ ℂ^d → ℂ^d ⊗ ℂ^m` and `x' = (1 ⊗ V)ᴴ x`, and `Φ ⊗ id` intertwines
the maps `1 ⊗ V` (`tensorId_one_kronecker_conj`). So `(Φ ⊗ id_m)(x y†)` is
`(1 ⊗ V) (Φ ⊗ id_d)(x' y'†) (1 ⊗ W)ᴴ`, whose trace norm is at most that of
`(Φ ⊗ id_d)(x' y'†)`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

variable {d : ℕ}

/-- The entries of `1 ⊗ V`. -/
lemma one_kronecker_apply {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℂ) (p : Fin d × Fin m)
    (q : Fin d × Fin k) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) p q = if p.1 = q.1 then V p.2 q.2 else 0 := by
  rw [kroneckerMap_apply, one_apply]
  split_ifs <;> simp

lemma one_kronecker_mul_apply {m k : ℕ} {ι : Type*} (V : Matrix (Fin m) (Fin k) ℂ)
    (Z : Matrix (Fin d × Fin k) ι ℂ) (p : Fin d × Fin m) (y : ι) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * Z) p y = ∑ b, V p.2 b * Z (p.1, b) y := by
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single p.1]
  · simp only [one_kronecker_apply, ↓reduceIte]
  · intro i hi
    simp [Ne.symm hi]

lemma mul_one_kronecker_apply {m k : ℕ} {ι : Type*} (U : Matrix (Fin k) (Fin m) ℂ)
    (Z : Matrix ι (Fin d × Fin k) ℂ) (y : ι) (q : Fin d × Fin m) :
    (Z * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ U)) y q = ∑ b, Z y (q.1, b) * U b q.2 := by
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single q.1]
  · simp only [one_kronecker_apply, ↓reduceIte]
  · intro i hi
    simp [hi]

lemma one_kronecker_mulVec_apply {m k : ℕ} (V : Matrix (Fin m) (Fin k) ℂ)
    (x : Fin d × Fin k → ℂ) (p : Fin d × Fin m) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) *ᵥ x) p = ∑ b, V p.2 b * x (p.1, b) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single p.1]
  · simp only [one_kronecker_apply, ↓reduceIte]
  · intro i hi
    simp [Ne.symm hi]

/-- The entries of `(1 ⊗ V) Z (1 ⊗ W)ᴴ`. -/
lemma one_kronecker_mul_mul_apply {m k : ℕ} (V W : Matrix (Fin m) (Fin k) ℂ)
    (Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) (p q : Fin d × Fin m) :
    (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * Z * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ) p q =
      ∑ b, ∑ b', V p.2 b * Z (p.1, b) (q.1, b') * star (W q.2 b') := by
  rw [conjTranspose_kronecker, conjTranspose_one, mul_one_kronecker_apply]
  simp only [one_kronecker_mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **Intertwining.** `Φ ⊗ id` commutes with the maps `1 ⊗ V` on the ancilla:
`(Φ ⊗ id_m)((1 ⊗ V) Z (1 ⊗ W)ᴴ) = (1 ⊗ V) (Φ ⊗ id_k)(Z) (1 ⊗ W)ᴴ`. -/
lemma tensorId_one_kronecker_conj (Φ : Superoperator d) {m k : ℕ}
    (V W : Matrix (Fin m) (Fin k) ℂ) (Z : Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ) :
    tensorId Φ m (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * Z *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ) =
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * tensorId Φ k Z *
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ := by
  ext p q
  rw [one_kronecker_mul_mul_apply, tensorId_apply]
  have h : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) * Z *
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ).submatrix (·, p.2) (·, q.2) =
      ∑ b, ∑ b', (V p.2 b * star (W q.2 b')) • Z.submatrix (·, b) (·, b') := by
    ext i j
    rw [submatrix_apply, one_kronecker_mul_mul_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  rw [h]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorId_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

section Schmidt

open scoped Matrix.Norms.L2Operator

/-- `(Qᵀ)ᴴ Qᵀ = (Q Qᴴ)ᵀ`. -/
lemma conjTranspose_transpose_mul_transpose {p q : Type*} [Fintype p] [Fintype q]
    (Q : Matrix p q ℂ) : (Qᵀ)ᴴ * Qᵀ = (Q * Qᴴ)ᵀ := by
  ext i j
  simp [mul_apply, mul_comm]

/-- **Schmidt decomposition.** Every vector `x` of `ℂ^d ⊗ ℂ^m` is `(1 ⊗ V) (1 ⊗ V)ᴴ x` for a
contraction `1 ⊗ V` with `V : ℂ^d → ℂ^m`; thus `x` lies in the range of a map from
`ℂ^d ⊗ ℂ^d`. -/
lemma exists_schmidt {m : ℕ} (x : Fin d × Fin m → ℂ) :
    ∃ V : Matrix (Fin m) (Fin d) ℂ, ‖(1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V‖ ≤ 1 ∧
      ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) *ᵥ
        (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ *ᵥ x) = x := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin d) (Fin m) ℂ, N = Matrix.of fun i a => x (i, a) :=
    ⟨_, rfl⟩
  refine ⟨(svdQ N)ᵀ, ?_, ?_⟩
  · apply l2_opNorm_le_one_of_idem
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_transpose_mul_transpose,
      ← transpose_mul, svdQ_mul_conjTranspose_idem]
  · have key : N * ((svdQ N)ᴴ * svdQ N) = N := by
      have h := svd_eq N
      calc N * ((svdQ N)ᴴ * svdQ N) = svdU N * svdD N * svdQ N * ((svdQ N)ᴴ * svdQ N) := by
            rw [← h]
        _ = svdU N * svdD N * (svdE N * svdQ N) := by
            rw [← svdQ_mul_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = N := by rw [svdE_mul_svdQ, ← h]
    rw [mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.mul_one]
    ext ⟨i, a⟩
    have h := congrFun (congrFun key i) a
    rw [mul_apply] at h
    rw [one_kronecker_mulVec_apply]
    conv_rhs => rw [show x (i, a) = N i a by rw [hN]; rfl, ← h]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [hN]
    simp [mul_apply, mul_comm]

end Schmidt

open scoped Matrix.Norms.L2Operator in
/-- **Stabilization** of the diamond norm [Wat18, Theorem 3.46]:
`‖(Φ ⊗ id_m)(X)‖₁ ≤ ‖Φ‖⋄ ‖X‖₁` for an ancilla of any dimension `m`. -/
theorem traceNorm_tensorId_le_diamondNorm_mul (Φ : Superoperator d) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    traceNorm (tensorId Φ m X) ≤ diamondNorm Φ * traceNorm X := by
  refine traceNorm_map_le_of_vecMulVec (tensorId Φ m) (fun x y hx hy => ?_) X
  obtain ⟨V, hV, hxV⟩ := exists_schmidt x
  obtain ⟨W, hW, hyW⟩ := exists_schmidt y
  obtain ⟨x', hx'⟩ : ∃ x', x' = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ *ᵥ x := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y', y' = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ *ᵥ y := ⟨_, rfl⟩
  rw [← hx'] at hxV
  rw [← hy'] at hyW
  have hx'1 : vnorm x' ≤ 1 := by
    rw [hx']
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V), vnorm_nonneg x]
  have hy'1 : vnorm y' ≤ 1 := by
    rw [hy']
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W), vnorm_nonneg y]
  have hxy : vecMulVec x (star y) = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) *
      vecMulVec x' (star y') * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W)ᴴ := by
    rw [mul_vecMulVec_mul_conjTranspose, hxV, hyW]
  rw [hxy, tensorId_one_kronecker_conj]
  calc _ ≤ traceNorm (tensorId Φ d (vecMulVec x' (star y'))) :=
        traceNorm_mul_mul_conjTranspose_le hV hW _
    _ ≤ diamondNorm Φ * traceNorm (vecMulVec x' (star y')) := traceNorm_tensorId_le Φ _
    _ ≤ diamondNorm Φ * (vnorm x' * vnorm y') :=
        mul_le_mul_of_nonneg_left (traceNorm_vecMulVec_le _ _) (diamondNorm_nonneg Φ)
    _ ≤ diamondNorm Φ * (1 * 1) := by
        gcongr
        · exact diamondNorm_nonneg Φ
        · exact vnorm_nonneg _
    _ = diamondNorm Φ := by ring

end OpenQuantumProblem37
