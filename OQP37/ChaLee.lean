/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP37.Stabilization

/-!
# The theorem of Cha and Lee

H. Cha and J. Lee, *Refining transposition bounds from traceless quantum perturbations*,
arXiv:2602.17748, prove `‖Θ ∘ Ψ‖⋄ ≤ (1/√2) ‖Θ‖⋄ ‖Ψ‖⋄` for the transposition map `Θ` and every
Hermiticity-preserving, trace-annihilating `Ψ`, in particular for `Ψ = id - T` with `T` a quantum
channel. This answers Open Quantum Problem 37.

The diamond norm here is a supremum over all `X` with `‖X‖₁ ≤ 1`, so the proof has two parts.

* Reduction to pure states. By `traceNorm_map_le_of_vecMulVec` it suffices to bound
  `Z = (Φ ⊗ id)(x y†)` for unit vectors `x`, `y`, where `Φ = Θ ∘ Ψ` is Hermiticity preserving.
  With the two half embeddings `A`, `B : ℂ^d → ℂ^{2d}` and `w = (1 ⊗ A) x + (1 ⊗ B) y`, the
  Hermitian matrix `M = (Φ ⊗ id_{2d})(w w†)` has `Z` as an off-diagonal block, so
  `2 ‖Z‖₁ ≤ ‖M‖₁` (`two_mul_traceNorm_le_of_isHermitian`). By the Schmidt decomposition
  `‖M‖₁ ≤ ‖(Φ ⊗ id_d)(w' w'†)‖₁` with `‖w'‖² ≤ ‖w‖² ≤ 2`.
* The estimate of Cha and Lee for `ρ = w' w'†`
  (`traceNorm_tensorId_transposeMap_comp_vecMulVec_le`): `Y = (Ψ ⊗ id)(ρ)` is Hermitian and
  traceless, so `‖(Θ ⊗ id)(Y)‖₁ ≤ d ‖(Θ ⊗ id)(Y)‖₂ = d ‖Y‖₂ ≤ (d / √2) ‖Y‖₁
  ≤ (d / √2) ‖Ψ‖⋄ ‖ρ‖₁`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

variable {d : ℕ}

/-- `Φ ⊗ id` is Hermiticity preserving when `Φ` is. -/
lemma tensorId_conjTranspose {Φ : Superoperator d} (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    tensorId Φ m Xᴴ = (tensorId Φ m X)ᴴ := by
  ext p q
  have h : Xᴴ.submatrix (·, p.2) (·, q.2) = (X.submatrix (·, q.2) (·, p.2))ᴴ := by
    ext i j
    simp
  rw [tensorId_apply, h, hΦ, conjTranspose_apply, conjTranspose_apply, tensorId_apply]

/-- The trace of `(Φ ⊗ id_m)(X)` is the sum of the traces of `Φ` applied to the diagonal
blocks of `X`. -/
lemma trace_tensorId (Φ : Superoperator d) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    (tensorId Φ m X).trace = ∑ a, (Φ (X.submatrix (·, a) (·, a))).trace := by
  simp only [trace, diag, tensorId_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma vnorm_sq_eq_re {n : Type*} [Fintype n] (x : n → ℂ) : vnorm x ^ 2 = (star x ⬝ᵥ x).re := by
  rw [vnorm_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- **The estimate of Cha and Lee** on pure states:
`‖((Θ ∘ Ψ) ⊗ id)(w w†)‖₁ ≤ (d / √2) ‖Ψ‖⋄ ‖w‖²` for Hermiticity-preserving, trace-annihilating
`Ψ`. -/
lemma traceNorm_tensorId_transposeMap_comp_vecMulVec_le (Ψ : Superoperator d)
    (hherm : ∀ X, Ψ Xᴴ = (Ψ X)ᴴ) (htr : ∀ X, (Ψ X).trace = 0) (w : Fin d × Fin d → ℂ) :
    traceNorm (tensorId (transposeMap d ∘ₗ Ψ) d (vecMulVec w (star w))) ≤
      d / √2 * diamondNorm Ψ * vnorm w ^ 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = tensorId Ψ d (vecMulVec w (star w)) := ⟨_, rfl⟩
  have hYh : Y.IsHermitian := by
    change Yᴴ = Y
    rw [hY, ← tensorId_conjTranspose hherm, conjTranspose_vecMulVec, star_star]
  have hYtr : Y.trace = 0 := by
    rw [hY, trace_tensorId]
    simp [htr]
  have hρ : traceNorm (vecMulVec w (star w)) = vnorm w ^ 2 := by
    rw [traceNorm_posSemidef (posSemidef_vecMulVec_self_star w), trace_vecMulVec, vnorm_sq_eq_re,
      dotProduct_comm]
  have hY1 : traceNorm Y ≤ diamondNorm Ψ * vnorm w ^ 2 := by
    rw [hY, ← hρ]
    exact traceNorm_tensorId_le Ψ _
  have h2 := two_mul_hsNormSq_le_traceNorm_sq hYh hYtr
  have h3 := traceNorm_sq_le_card_mul_hsNormSq (tensorId (transposeMap d) d Y)
  rw [hsNormSq_tensorId_transposeMap, Fintype.card_prod, Fintype.card_fin] at h3
  rw [tensorId_comp, LinearMap.comp_apply, ← hY]
  have hc : 0 ≤ d / √2 * traceNorm Y := by
    have := traceNorm_nonneg Y
    positivity
  calc traceNorm (tensorId (transposeMap d) d Y) ≤ d / √2 * traceNorm Y := by
        refine (sq_le_sq₀ (traceNorm_nonneg _) hc).mp ?_
        calc traceNorm (tensorId (transposeMap d) d Y) ^ 2 ≤ ((d : ℝ) * d) * hsNormSq Y := by
              exact_mod_cast h3
          _ ≤ ((d : ℝ) * d) * (traceNorm Y ^ 2 / 2) := by
              gcongr
              linarith
          _ = (d / √2 * traceNorm Y) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
              ring
    _ ≤ d / √2 * (diamondNorm Ψ * vnorm w ^ 2) := by gcongr
    _ = d / √2 * diamondNorm Ψ * vnorm w ^ 2 := by ring

/-! ### The Hermitian dilation -/

/-- The isometry `ℂ^d → ℂ^{d+d}` onto the first half. -/
def embL (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℂ :=
  Matrix.of fun a b => if a = Fin.castAdd d b then 1 else 0

/-- The isometry `ℂ^d → ℂ^{d+d}` onto the second half. -/
def embR (d : ℕ) : Matrix (Fin (d + d)) (Fin d) ℂ :=
  Matrix.of fun a b => if a = Fin.natAdd d b then 1 else 0

lemma embL_conjTranspose_mul : (embL d)ᴴ * embL d = 1 := by
  ext b b'
  simp [embL, mul_apply, one_apply, eq_comm]

lemma embR_conjTranspose_mul : (embR d)ᴴ * embR d = 1 := by
  ext b b'
  simp [embR, mul_apply, one_apply, eq_comm]

lemma embL_conjTranspose_mul_embR : (embL d)ᴴ * embR d = 0 := by
  ext b b'
  simp only [embL, embR, mul_apply, conjTranspose_apply, of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : a = Fin.castAdd d b
  · subst h
    have h' : Fin.castAdd d b ≠ Fin.natAdd d b' := by
      rw [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    simp only [h', ↓reduceIte, mul_zero]
  · simp [h]

lemma one_kronecker_conjTranspose_mul {m : ℕ} (V W : Matrix (Fin m) (Fin d) ℂ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ W) =
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (Vᴴ * W) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]

lemma star_mulVec_dotProduct_mulVec {p q : Type*} [Fintype p] [Fintype q]
    (M N : Matrix p q ℂ) (u v : q → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = star u ⬝ᵥ ((Mᴴ * N) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

open scoped Matrix.Norms.L2Operator in
/-- The rank-one bound for `Θ ∘ Ψ`: `‖((Θ ∘ Ψ) ⊗ id)(x y†)‖₁ ≤ (1/√2) d ‖Ψ‖⋄` for
`‖x‖, ‖y‖ ≤ 1`. -/
lemma traceNorm_tensorId_transposeMap_comp_vecMulVec_le' (Ψ : Superoperator d)
    (hherm : ∀ X, Ψ Xᴴ = (Ψ X)ᴴ) (htr : ∀ X, (Ψ X).trace = 0) (x y : Fin d × Fin d → ℂ)
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) :
    traceNorm (tensorId (transposeMap d ∘ₗ Ψ) d (vecMulVec x (star y))) ≤
      1 / √2 * d * diamondNorm Ψ := by
  have hΦ : ∀ X, (transposeMap d ∘ₗ Ψ) Xᴴ = ((transposeMap d ∘ₗ Ψ) X)ᴴ := fun X => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hherm]
    rfl
  -- the two half embeddings `1 ⊗ A`, `1 ⊗ B` of `ℂ^d ⊗ ℂ^d` into `ℂ^d ⊗ ℂ^{d+d}`
  obtain ⟨A, hAdef⟩ : ∃ A, A = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ embL d := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ embR d := ⟨_, rfl⟩
  have hA : Aᴴ * A = 1 := by
    rw [hAdef, one_kronecker_conjTranspose_mul, embL_conjTranspose_mul, one_kronecker_one]
  have hB : Bᴴ * B = 1 := by
    rw [hBdef, one_kronecker_conjTranspose_mul, embR_conjTranspose_mul, one_kronecker_one]
  have hAB : Aᴴ * B = 0 := by
    rw [hAdef, hBdef, one_kronecker_conjTranspose_mul, embL_conjTranspose_mul_embR,
      kronecker_zero]
  have hBA : Bᴴ * A = 0 := by
    rw [← conjTranspose_conjTranspose (Bᴴ * A), conjTranspose_mul, conjTranspose_conjTranspose,
      hAB, conjTranspose_zero]
  -- the dilated vector `w = (1 ⊗ A) x + (1 ⊗ B) y`
  obtain ⟨w, hw⟩ : ∃ w, w = A *ᵥ x + B *ᵥ y := ⟨_, rfl⟩
  have hwx : Aᴴ *ᵥ w = x := by
    rw [hw, mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hAB, one_mulVec, zero_mulVec, add_zero]
  have hwy : Bᴴ *ᵥ w = y := by
    rw [hw, mulVec_add, mulVec_mulVec, mulVec_mulVec, hB, hBA, one_mulVec, zero_mulVec, zero_add]
  have hwn : vnorm w ^ 2 = vnorm x ^ 2 + vnorm y ^ 2 := by
    rw [vnorm_sq_eq_re, vnorm_sq_eq_re, vnorm_sq_eq_re, hw, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add, star_mulVec_dotProduct_mulVec,
      star_mulVec_dotProduct_mulVec, star_mulVec_dotProduct_mulVec,
      star_mulVec_dotProduct_mulVec, hA, hB, hAB, hBA, one_mulVec, one_mulVec, zero_mulVec,
      zero_mulVec, dotProduct_zero, dotProduct_zero, add_zero, zero_add, Complex.add_re]
  -- the Hermitian matrix `M` has `Z = ((Θ ∘ Ψ) ⊗ id)(x y†)` as an off-diagonal block
  obtain ⟨M, hMdef⟩ : ∃ M, M = tensorId (transposeMap d ∘ₗ Ψ) (d + d) (vecMulVec w (star w)) :=
    ⟨_, rfl⟩
  have hM : Mᴴ = M := by
    rw [hMdef, ← tensorId_conjTranspose hΦ, conjTranspose_vecMulVec, star_star]
  have hZ : Aᴴ * M * B = tensorId (transposeMap d ∘ₗ Ψ) d (vecMulVec x (star y)) := by
    have e1 : Aᴴ = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (embL d)ᴴ := by
      rw [hAdef, conjTranspose_kronecker, conjTranspose_one]
    have e2 : B = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (embR d)ᴴ)ᴴ := by
      rw [hBdef, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
    have e3 : (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (embR d)ᴴ = Bᴴ := by
      rw [hBdef, conjTranspose_kronecker, conjTranspose_one]
    rw [hMdef, e1, e2, ← tensorId_one_kronecker_conj, mul_vecMulVec_mul_conjTranspose, ← e1, e3,
      hwx, hwy]
  have hdil := two_mul_traceNorm_le_of_isHermitian hA hB hAB hM
  rw [hZ] at hdil
  -- the Schmidt decomposition of `w`
  obtain ⟨V, hV, hwV⟩ := exists_schmidt w
  obtain ⟨w', hw'⟩ : ∃ w', w' = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ *ᵥ w := ⟨_, rfl⟩
  rw [← hw'] at hwV
  have hw'n : vnorm w' ≤ vnorm w := by
    rw [hw']
    refine (vnorm_mulVec_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V), vnorm_nonneg w]
  have hMle : traceNorm M ≤
      traceNorm (tensorId (transposeMap d ∘ₗ Ψ) d (vecMulVec w' (star w'))) := by
    have e : vecMulVec w (star w) = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V) *
        vecMulVec w' (star w') * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ V)ᴴ := by
      rw [mul_vecMulVec_mul_conjTranspose, hwV]
    rw [hMdef, e, tensorId_one_kronecker_conj]
    exact traceNorm_mul_mul_conjTranspose_le hV hV _
  have hCL := traceNorm_tensorId_transposeMap_comp_vecMulVec_le Ψ hherm htr w'
  have hw2 : vnorm w' ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ (vnorm_nonneg _) hw'n 2
    rw [hwn] at h
    nlinarith [vnorm_nonneg x, vnorm_nonneg y]
  have hK : 0 ≤ d / √2 * diamondNorm Ψ := by
    have := diamondNorm_nonneg Ψ
    positivity
  have h2 : d / √2 * diamondNorm Ψ * vnorm w' ^ 2 ≤ d / √2 * diamondNorm Ψ * 2 :=
    mul_le_mul_of_nonneg_left hw2 hK
  have hfinal : 1 / √2 * d * diamondNorm Ψ = d / √2 * diamondNorm Ψ := by ring
  rw [hfinal]
  linarith

/-- **Cha and Lee, Remark 1.** `‖Θ ∘ Ψ‖⋄ ≤ (1/√2) ‖Θ‖⋄ ‖Ψ‖⋄` for every Hermiticity-preserving,
trace-annihilating `Ψ`. -/
theorem diamondNorm_transposeMap_comp_le (d : ℕ) (Ψ : Superoperator d)
    (hherm : ∀ X, Ψ Xᴴ = (Ψ X)ᴴ) (htr : ∀ X, (Ψ X).trace = 0) :
    diamondNorm (transposeMap d ∘ₗ Ψ) ≤
      1 / √2 * diamondNorm (transposeMap d) * diamondNorm Ψ := by
  rw [diamondNorm_transposeMap]
  have hc : 0 ≤ 1 / √2 * (d : ℝ) * diamondNorm Ψ := by
    have := diamondNorm_nonneg Ψ
    positivity
  refine diamondNorm_le_of_forall fun X hX => ?_
  calc traceNorm (tensorId (transposeMap d ∘ₗ Ψ) d X)
      ≤ (1 / √2 * d * diamondNorm Ψ) * traceNorm X :=
        traceNorm_map_le_of_vecMulVec _
          (fun x y hx hy => traceNorm_tensorId_transposeMap_comp_vecMulVec_le' Ψ hherm htr x y hx hy)
          X
    _ ≤ 1 / √2 * d * diamondNorm Ψ := mul_le_of_le_one_right hc hX

/-! ### Quantum channels -/

/-- The spectral decomposition of a Hermitian matrix as a real combination of rank-one
projections. -/
lemma isHermitian_eq_sum_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = ∑ j, (hH.eigenvalues j : ℂ) •
      vecMulVec (fun i => (hH.eigenvectorUnitary : Matrix n n ℂ) i j)
        (star fun i => (hH.eigenvectorUnitary : Matrix n n ℂ) i j) := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i k
  rw [Matrix.sum_apply]
  simp only [mul_apply, diagonal_apply, Function.comp_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_eq_mul,
    Matrix.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.ofReal_eq_complex_ofReal]
  ring

/-- A completely positive map is positive (take `m = 1`). -/
lemma IsCompletelyPositive.posSemidef_apply {T : Superoperator d} (hT : IsCompletelyPositive T)
    {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosSemidef) : (T P).PosSemidef := by
  have h := hT 1 (P.submatrix Prod.fst Prod.fst) (hP.submatrix _)
  have e : tensorId T 1 (P.submatrix Prod.fst Prod.fst) = (T P).submatrix Prod.fst Prod.fst := by
    ext p q
    rfl
  rw [e] at h
  exact h.submatrix (fun i : Fin d => (i, (0 : Fin 1)))

/-- A completely positive map maps Hermitian matrices to Hermitian matrices. -/
lemma IsCompletelyPositive.isHermitian_apply {T : Superoperator d} (hT : IsCompletelyPositive T)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) : (T H).IsHermitian := by
  rw [isHermitian_eq_sum_vecMulVec hH, map_sum]
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, conjTranspose_smul,
    (hT.posSemidef_apply (posSemidef_vecMulVec_self_star _)).isHermitian.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- A completely positive map is Hermiticity preserving. -/
lemma IsCompletelyPositive.map_conjTranspose {T : Superoperator d} (hT : IsCompletelyPositive T)
    (X : Matrix (Fin d) (Fin d) ℂ) : T Xᴴ = (T X)ᴴ := by
  obtain ⟨H₁, h1⟩ : ∃ H, H = (1 / 2 : ℂ) • (X + Xᴴ) := ⟨_, rfl⟩
  obtain ⟨H₂, h2⟩ : ∃ H, H = (-Complex.I / 2) • (X - Xᴴ) := ⟨_, rfl⟩
  have hH₁ : H₁.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [h1, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have hH₂ : H₂.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [h2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    ext i j
    simp
    ring
  have hX : X = H₁ + Complex.I • H₂ := by
    rw [h1, h2]
    ext i j
    simp
    ring_nf
    simp [Complex.I_sq]
    ring
  have hXh : Xᴴ = H₁ - Complex.I • H₂ := by
    rw [hX, conjTranspose_add, conjTranspose_smul, hH₁.eq, hH₂.eq, Complex.star_def,
      Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  rw [hXh, map_sub, map_smul]
  conv_rhs => rw [hX]
  rw [map_add, map_smul, conjTranspose_add, conjTranspose_smul, (hT.isHermitian_apply hH₁).eq,
    (hT.isHermitian_apply hH₂).eq, Complex.star_def, Complex.conj_I, neg_smul,
    ← sub_eq_add_neg]

/-- **Cha and Lee, Theorem 1.** The constant `1/√2` is admissible in Open Quantum Problem 37. -/
theorem isSubmultiplicativityConstant_inv_sqrt_two : IsSubmultiplicativityConstant (1 / √2) :=
  fun d T hT => diamondNorm_transposeMap_comp_le d (LinearMap.id - T)
    (fun X => by
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sub_apply, LinearMap.id_apply,
        hT.1.map_conjTranspose, conjTranspose_sub])
    (fun X => by rw [LinearMap.sub_apply, LinearMap.id_apply, trace_sub, hT.2 X, sub_self])

/-- **Open Quantum Problem 37** has a positive answer: there is an admissible constant
`α < 1`, namely `α = 1/√2`. -/
theorem exists_isSubmultiplicativityConstant_lt_one :
    ∃ α < 1, IsSubmultiplicativityConstant α := by
  refine ⟨1 / √2, ?_, isSubmultiplicativityConstant_inv_sqrt_two⟩
  rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]
  norm_num

end OpenQuantumProblem37
