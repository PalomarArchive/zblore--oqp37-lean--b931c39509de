/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP37.FCApi

/-!
# The trace norm through contractions

A singular value decomposition built from the spectral theorem for `N * Nᴴ` gives the
variational description of the trace norm: `‖tr (C X)‖ ≤ ‖X‖₁` for every contraction `C`
(`norm_trace_mul_le_traceNorm`), with equality for a partial isometry `C`
(`exists_trace_mul_eq_traceNorm`). Here a contraction is a matrix of norm at most `1` in the
operator norm `Matrix.Norms.L2Operator`. Consequences:

* the triangle inequality `traceNorm_add_le` and `traceNorm_sum_le`;
* `traceNorm_mul_mul_conjTranspose_le`: `‖A X Bᴴ‖₁ ≤ ‖X‖₁` for contractions `A`, `B`;
* `traceNorm_vecMulVec_le`: `‖x y†‖₁ ≤ ‖x‖ ‖y‖`;
* `traceNorm_map_le_of_vecMulVec`: a linear map is bounded on the trace norm unit ball as soon as
  it is bounded on the rank-one matrices `x y†` with unit vectors `x`, `y`;
* `two_mul_traceNorm_le_of_isHermitian`: `2 ‖Aᴴ M B‖₁ ≤ ‖M‖₁` for Hermitian `M` and isometries
  `A`, `B` with orthogonal ranges;
* `two_mul_hsNormSq_le_traceNorm_sq`: `2 ‖Y‖₂² ≤ ‖Y‖₁²` for traceless Hermitian `Y`, the bound
  `‖Y‖₂ ≤ ‖Y‖₁ / √2` used by Cha and Lee.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

/-! ### Euclidean norms of vectors -/

section Vec

variable {n : Type*} [Fintype n]

/-- The Euclidean norm of a complex vector. -/
def vnorm (x : n → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖

lemma vnorm_nonneg (x : n → ℂ) : 0 ≤ vnorm x := norm_nonneg _

lemma vnorm_sq (x : n → ℂ) : vnorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  rw [vnorm, EuclideanSpace.norm_sq_eq]

lemma norm_apply_le_vnorm (x : n → ℂ) (i : n) : ‖x i‖ ≤ vnorm x :=
  PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ n) i

/-- The Cauchy–Schwarz inequality. -/
lemma norm_star_dotProduct_le (x y : n → ℂ) : ‖star y ⬝ᵥ x‖ ≤ vnorm y * vnorm x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ n)
    (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma vnorm_single_one [DecidableEq n] (j : n) : vnorm (Pi.single j (1 : ℂ)) = 1 := by
  have h : vnorm (Pi.single j (1 : ℂ)) ^ 2 = 1 := by
    rw [vnorm_sq, Finset.sum_eq_single j (fun b _ hb => by simp [hb])
      (by simp)]
    simp
  exact (pow_eq_one_iff_of_nonneg (vnorm_nonneg _) two_ne_zero).mp h

end Vec

/-! ### Contractions -/

section Contraction

open scoped Matrix.Norms.L2Operator

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq l] [DecidableEq m]
  [DecidableEq n]

omit [DecidableEq m] in
lemma vnorm_mulVec_le (A : Matrix m n ℂ) (x : n → ℂ) : vnorm (A *ᵥ x) ≤ ‖A‖ * vnorm x :=
  l2_opNorm_mulVec A (WithLp.toLp 2 x)

omit [DecidableEq m] in
lemma vnorm_col_le (A : Matrix m n ℂ) (j : n) : vnorm (fun i => A i j) ≤ ‖A‖ := by
  have h := vnorm_mulVec_le A (Pi.single j 1)
  rw [vnorm_single_one, mul_one, mulVec_single_one] at h
  exact h

omit [DecidableEq m] in
lemma norm_apply_le_l2_opNorm (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  (norm_apply_le_vnorm (fun i => A i j) i).trans (vnorm_col_le A j)

omit [DecidableEq m] in
/-- A partial isometry, i.e. a matrix `C` for which `Cᴴ * C` is idempotent, is a contraction. -/
lemma l2_opNorm_le_one_of_idem {C : Matrix m n ℂ} (h : Cᴴ * C * (Cᴴ * C) = Cᴴ * C) :
    ‖C‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self C
  have h2 := l2_opNorm_conjTranspose_mul_self (Cᴴ * C)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, h, h1] at h2
  by_contra hc
  have h1' : 1 < ‖C‖ := lt_of_not_ge hc
  have h3 : 0 < ‖C‖ * ‖C‖ * (‖C‖ * ‖C‖ - 1) :=
    mul_pos (by positivity) (by nlinarith)
  nlinarith

omit [DecidableEq l] in
lemma l2_opNorm_mul_le_one {A : Matrix l m ℂ} {B : Matrix m n ℂ} (hA : ‖A‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (l2_opNorm_mul A B).trans (by nlinarith [norm_nonneg A, norm_nonneg B])

lemma l2_opNorm_conjTranspose_le_one {A : Matrix m n ℂ} (hA : ‖A‖ ≤ 1) : ‖Aᴴ‖ ≤ 1 := by
  rwa [l2_opNorm_conjTranspose]

omit [DecidableEq m] in
lemma l2_opNorm_le_one_of_conjTranspose_mul_self {A : Matrix m n ℂ} (hA : Aᴴ * A = 1) :
    ‖A‖ ≤ 1 :=
  l2_opNorm_le_one_of_idem (by rw [hA, one_mul])

end Contraction

/-! ### A singular value decomposition -/

section Factor

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]

/-- The unitary matrix of eigenvectors of `N * Nᴴ`. -/
def svdU (N : Matrix p q ℂ) : Matrix p p ℂ :=
  ((isHermitian_mul_conjTranspose_self N).eigenvectorUnitary : Matrix p p ℂ)

/-- The eigenvalues of `N * Nᴴ`. -/
def svdμ (N : Matrix p q ℂ) : p → ℝ := (isHermitian_mul_conjTranspose_self N).eigenvalues

/-- The singular values of `N`, the square roots of the eigenvalues of `N * Nᴴ`. -/
def svdσ (N : Matrix p q ℂ) (i : p) : ℝ := √(svdμ N i)

/-- The diagonal matrix of singular values. -/
def svdD (N : Matrix p q ℂ) : Matrix p p ℂ := diagonal fun i => (svdσ N i : ℂ)

/-- The rows of `svdQ N` are the normalized nonzero rows of `(svdU N)ᴴ * N`, so that
`N = svdU N * svdD N * svdQ N`. -/
def svdQ (N : Matrix p q ℂ) : Matrix p q ℂ :=
  diagonal (fun i => ((svdσ N i : ℂ))⁻¹) * ((svdU N)ᴴ * N)

/-- The diagonal projection onto the nonzero singular values. -/
def svdE (N : Matrix p q ℂ) : Matrix p p ℂ :=
  diagonal fun i => if svdσ N i = 0 then 0 else 1

variable (N : Matrix p q ℂ)

lemma svdU_conjTranspose_mul : (svdU N)ᴴ * svdU N = 1 := Unitary.coe_star_mul_self _

lemma svdU_mul_conjTranspose : svdU N * (svdU N)ᴴ = 1 := Unitary.coe_mul_star_self _

lemma svdμ_nonneg (i : p) : 0 ≤ svdμ N i :=
  (posSemidef_self_mul_conjTranspose N).eigenvalues_nonneg i

lemma svdσ_nonneg (i : p) : 0 ≤ svdσ N i := Real.sqrt_nonneg _

lemma svdσ_sq (i : p) : svdσ N i ^ 2 = svdμ N i := Real.sq_sqrt (svdμ_nonneg N i)

lemma svdD_conjTranspose : (svdD N)ᴴ = svdD N := by
  simp [svdD, diagonal_conjTranspose]

lemma svdU_conjTranspose_mul_mul :
    (svdU N)ᴴ * (N * Nᴴ) * svdU N = diagonal fun i => (svdμ N i : ℂ) := by
  have h := (isHermitian_mul_conjTranspose_self N).conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [svdU, svdμ, Function.comp_def, star_eq_conjTranspose] using h

lemma svdR_mul_conjTranspose :
    ((svdU N)ᴴ * N) * ((svdU N)ᴴ * N)ᴴ = diagonal fun i => (svdμ N i : ℂ) := by
  rw [← svdU_conjTranspose_mul_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma svdR_eq_zero {j : p} (hj : svdσ N j = 0) (k : q) : ((svdU N)ᴴ * N) j k = 0 := by
  have hμ : svdμ N j = 0 := by rw [← svdσ_sq, hj]; simp
  have h := congrFun (congrFun (svdR_mul_conjTranspose N) j) j
  rw [diagonal_apply_eq, hμ, Complex.ofReal_zero, mul_apply] at h
  have h3 : ∀ k, ((svdU N)ᴴ * N) j k * ((svdU N)ᴴ * N)ᴴ k j =
      ((‖((svdU N)ᴴ * N) j k‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h3] at h
  have h2 : ∑ k, ‖((svdU N)ᴴ * N) j k‖ ^ 2 = 0 := by exact_mod_cast h
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp h2 k
    (Finset.mem_univ _)
  simpa using h4

lemma svdE_mul_inv : svdE N * diagonal (fun i => ((svdσ N i : ℂ))⁻¹) =
    diagonal (fun i => ((svdσ N i : ℂ))⁻¹) := by
  rw [svdE, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs with h <;> simp [h]

lemma svdD_mul_svdE : svdD N * svdE N = svdD N := by
  rw [svdE, svdD, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs with h <;> simp [h]

lemma svdE_mul_svdE : svdE N * svdE N = svdE N := by
  rw [svdE, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs with h <;> simp

lemma svdQ_mul_conjTranspose : svdQ N * (svdQ N)ᴴ = svdE N := by
  rw [svdQ, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((svdU N)ᴴ * N),
    svdR_mul_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_mul_diagonal, svdE]
  congr 1
  funext i
  split_ifs with h
  · simp [h]
  · have hμ : (svdμ N i : ℂ) = (svdσ N i : ℂ) * (svdσ N i : ℂ) := by
      rw [← svdσ_sq]; push_cast; ring
    have h' : (svdσ N i : ℂ) ≠ 0 := by exact_mod_cast h
    rw [hμ, Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp

lemma svdE_mul_svdQ : svdE N * svdQ N = svdQ N := by
  rw [svdQ, ← Matrix.mul_assoc, svdE_mul_inv]

lemma svdQ_conjTranspose_mul_idem :
    (svdQ N)ᴴ * svdQ N * ((svdQ N)ᴴ * svdQ N) = (svdQ N)ᴴ * svdQ N := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (svdQ N), svdQ_mul_conjTranspose, svdE_mul_svdQ]

lemma svdQ_mul_conjTranspose_idem :
    svdQ N * (svdQ N)ᴴ * (svdQ N * (svdQ N)ᴴ) = svdQ N * (svdQ N)ᴴ := by
  rw [svdQ_mul_conjTranspose, svdE_mul_svdE]

lemma svdD_mul_svdQ : svdD N * svdQ N = (svdU N)ᴴ * N := by
  ext j k
  rw [svdQ, ← Matrix.mul_assoc, svdD, diagonal_mul_diagonal, diagonal_mul]
  by_cases h : svdσ N j = 0
  · simp [h, svdR_eq_zero N h k]
  · have h' : (svdσ N j : ℂ) ≠ 0 := by exact_mod_cast h
    simp [h']

/-- The singular value decomposition `N = U D Q`. -/
lemma svd_eq : N = svdU N * svdD N * svdQ N := by
  rw [Matrix.mul_assoc, svdD_mul_svdQ, ← Matrix.mul_assoc, svdU_mul_conjTranspose,
    Matrix.one_mul]

/-- The trace norm of `X` is the sum of the singular values of `Xᴴ`. -/
lemma traceNorm_eq_sum_svdσ {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    traceNorm X = ∑ j, svdσ Xᴴ j := by
  have h : traceNorm X = (CFC.sqrt (Xᴴ * Xᴴᴴ)).trace.re := by
    rw [conjTranspose_conjTranspose]; rfl
  rw [h, trace_sqrt_eq_sum_sqrt_eigenvalues (posSemidef_self_mul_conjTranspose Xᴴ)]
  simp [svdσ, svdμ]

end Factor


/-! ### The variational description of the trace norm -/

section Variational

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `X = Qᴴ D Uᴴ`, the singular value decomposition of `X` read off from that of `Xᴴ`. -/
lemma eq_svd_conjTranspose (X : Matrix n n ℂ) :
    X = (svdQ Xᴴ)ᴴ * svdD Xᴴ * (svdU Xᴴ)ᴴ := by
  conv_lhs => rw [← conjTranspose_conjTranspose X, svd_eq Xᴴ]
  rw [conjTranspose_mul, conjTranspose_mul, svdD_conjTranspose, Matrix.mul_assoc]

lemma trace_mul_svdD (A N : Matrix n n ℂ) :
    (A * svdD N).trace = ∑ j, A j j * (svdσ N j : ℂ) := by
  simp [trace, svdD, mul_diagonal]

lemma l2_opNorm_svdQ_conjTranspose_le_one (N : Matrix n n ℂ) : ‖(svdQ N)ᴴ‖ ≤ 1 :=
  l2_opNorm_conjTranspose_le_one (l2_opNorm_le_one_of_idem (svdQ_conjTranspose_mul_idem N))

lemma l2_opNorm_svdU_le_one (N : Matrix n n ℂ) : ‖svdU N‖ ≤ 1 :=
  l2_opNorm_le_one_of_conjTranspose_mul_self (svdU_conjTranspose_mul N)

/-- **Variational bound.** `‖tr (C X)‖ ≤ ‖X‖₁` for every contraction `C`. -/
lemma norm_trace_mul_le_traceNorm {C : Matrix n n ℂ} (hC : ‖C‖ ≤ 1) (X : Matrix n n ℂ) :
    ‖(C * X).trace‖ ≤ traceNorm X := by
  have hU : ‖(svdU Xᴴ)ᴴ‖ ≤ 1 := l2_opNorm_conjTranspose_le_one (l2_opNorm_svdU_le_one Xᴴ)
  have hM : ‖(svdU Xᴴ)ᴴ * C * (svdQ Xᴴ)ᴴ‖ ≤ 1 :=
    l2_opNorm_mul_le_one (l2_opNorm_mul_le_one hU hC) (l2_opNorm_svdQ_conjTranspose_le_one Xᴴ)
  have htr : (C * X).trace = ((svdU Xᴴ)ᴴ * C * (svdQ Xᴴ)ᴴ * svdD Xᴴ).trace := by
    calc (C * X).trace = (C * ((svdQ Xᴴ)ᴴ * svdD Xᴴ * (svdU Xᴴ)ᴴ)).trace := by
          rw [← eq_svd_conjTranspose X]
      _ = (C * ((svdQ Xᴴ)ᴴ * svdD Xᴴ) * (svdU Xᴴ)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((svdU Xᴴ)ᴴ * (C * ((svdQ Xᴴ)ᴴ * svdD Xᴴ))).trace := trace_mul_comm _ _
      _ = ((svdU Xᴴ)ᴴ * C * (svdQ Xᴴ)ᴴ * svdD Xᴴ).trace := by simp only [Matrix.mul_assoc]
  rw [htr, trace_mul_svdD, traceNorm_eq_sum_svdσ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (svdσ_nonneg _ j)]
  exact mul_le_of_le_one_left (svdσ_nonneg _ j) ((norm_apply_le_l2_opNorm _ j j).trans hM)

/-- **Attainment.** There is a partial isometry `C` with `tr (C X) = ‖X‖₁`; both `Cᴴ C` and
`C Cᴴ` are idempotent. -/
lemma exists_trace_mul_eq_traceNorm (X : Matrix n n ℂ) :
    ∃ C : Matrix n n ℂ, Cᴴ * C * (Cᴴ * C) = Cᴴ * C ∧ C * Cᴴ * (C * Cᴴ) = C * Cᴴ ∧
      (C * X).trace = traceNorm X := by
  have hUU : (svdU Xᴴ)ᴴ * svdU Xᴴ = 1 := svdU_conjTranspose_mul Xᴴ
  refine ⟨svdU Xᴴ * svdQ Xᴴ, ?_, ?_, ?_⟩
  · have h : (svdU Xᴴ * svdQ Xᴴ)ᴴ * (svdU Xᴴ * svdQ Xᴴ) = (svdQ Xᴴ)ᴴ * svdQ Xᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (svdU Xᴴ)ᴴ, hUU,
        Matrix.one_mul]
    rw [h]
    exact svdQ_conjTranspose_mul_idem Xᴴ
  · have h : (svdU Xᴴ * svdQ Xᴴ) * (svdU Xᴴ * svdQ Xᴴ)ᴴ = svdU Xᴴ * svdE Xᴴ * (svdU Xᴴ)ᴴ := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (svdQ Xᴴ),
        svdQ_mul_conjTranspose, ← Matrix.mul_assoc]
    rw [h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (svdU Xᴴ)ᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc (svdE Xᴴ),
      svdE_mul_svdE]
  · have htr : (svdU Xᴴ * svdQ Xᴴ * X).trace = (svdQ Xᴴ * (svdQ Xᴴ)ᴴ * svdD Xᴴ).trace := by
      calc (svdU Xᴴ * svdQ Xᴴ * X).trace
          = (svdU Xᴴ * svdQ Xᴴ * ((svdQ Xᴴ)ᴴ * svdD Xᴴ * (svdU Xᴴ)ᴴ)).trace := by
            rw [← eq_svd_conjTranspose X]
        _ = (svdU Xᴴ * svdQ Xᴴ * ((svdQ Xᴴ)ᴴ * svdD Xᴴ) * (svdU Xᴴ)ᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((svdU Xᴴ)ᴴ * (svdU Xᴴ * svdQ Xᴴ * ((svdQ Xᴴ)ᴴ * svdD Xᴴ))).trace :=
            trace_mul_comm _ _
        _ = (svdQ Xᴴ * (svdQ Xᴴ)ᴴ * svdD Xᴴ).trace := by
            simp only [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [htr, svdQ_mul_conjTranspose, svdE, trace_mul_svdD, traceNorm_eq_sum_svdσ]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : svdσ Xᴴ j = 0 <;> simp [h]

/-- The attaining partial isometry is a contraction. -/
lemma exists_l2_opNorm_le_one_trace_mul_eq (X : Matrix n n ℂ) :
    ∃ C : Matrix n n ℂ, ‖C‖ ≤ 1 ∧ (C * X).trace = traceNorm X := by
  obtain ⟨C, hC, -, h⟩ := exists_trace_mul_eq_traceNorm X
  exact ⟨C, l2_opNorm_le_one_of_idem hC, h⟩

/-- The **triangle inequality** for the trace norm. -/
lemma traceNorm_add_le (X Y : Matrix n n ℂ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨C, hC, h⟩ := exists_l2_opNorm_le_one_trace_mul_eq (X + Y)
  have h' : traceNorm (X + Y) = ((C * X).trace + (C * Y).trace).re := by
    rw [← trace_add, ← Matrix.mul_add, h, Complex.ofReal_re]
  rw [h', Complex.add_re]
  exact add_le_add ((Complex.re_le_norm _).trans (norm_trace_mul_le_traceNorm hC X))
    ((Complex.re_le_norm _).trans (norm_trace_mul_le_traceNorm hC Y))

/-- The triangle inequality for finite sums. -/
lemma traceNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    traceNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, traceNorm (f i) :=
  Finset.le_sum_of_subadditive traceNorm traceNorm_zero.le traceNorm_add_le s f

lemma traceNorm_eq_norm_trace_mul {C X : Matrix n n ℂ}
    (h : (C * X).trace = traceNorm X) : traceNorm X = ‖(C * X).trace‖ := by
  rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]

/-- Contractions do not increase the trace norm: `‖A X Bᴴ‖₁ ≤ ‖X‖₁`. -/
lemma traceNorm_mul_mul_conjTranspose_le {n' : Type*} [Fintype n'] [DecidableEq n']
    {A B : Matrix n' n ℂ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (X : Matrix n n ℂ) :
    traceNorm (A * X * Bᴴ) ≤ traceNorm X := by
  obtain ⟨C, hC, h⟩ := exists_l2_opNorm_le_one_trace_mul_eq (A * X * Bᴴ)
  have hC' : ‖Bᴴ * C * A‖ ≤ 1 :=
    l2_opNorm_mul_le_one (l2_opNorm_mul_le_one (l2_opNorm_conjTranspose_le_one hB) hC) hA
  have htr : (C * (A * X * Bᴴ)).trace = (Bᴴ * C * A * X).trace := by
    calc (C * (A * X * Bᴴ)).trace = (C * A * X * Bᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Bᴴ * (C * A * X)).trace := trace_mul_comm _ _
      _ = (Bᴴ * C * A * X).trace := by simp only [Matrix.mul_assoc]
  rw [traceNorm_eq_norm_trace_mul h, htr]
  exact norm_trace_mul_le_traceNorm hC' X

omit [DecidableEq n] in
/-- `A (x y†) Bᴴ = (A x) (B y)†`. -/
lemma mul_vecMulVec_mul_conjTranspose {n' : Type*} [Fintype n'] (A B : Matrix n' n ℂ)
    (x y : n → ℂ) : A * vecMulVec x (star y) * Bᴴ = vecMulVec (A *ᵥ x) (star (B *ᵥ y)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The trace norm of a rank-one matrix: `‖x y†‖₁ ≤ ‖x‖ ‖y‖`. -/
lemma traceNorm_vecMulVec_le (x y : n → ℂ) :
    traceNorm (vecMulVec x (star y)) ≤ vnorm x * vnorm y := by
  obtain ⟨C, hC, h⟩ := exists_l2_opNorm_le_one_trace_mul_eq (vecMulVec x (star y))
  have htr : (C * vecMulVec x (star y)).trace = star y ⬝ᵥ (C *ᵥ x) := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [traceNorm_eq_norm_trace_mul h, htr]
  calc ‖star y ⬝ᵥ (C *ᵥ x)‖ ≤ vnorm y * vnorm (C *ᵥ x) := norm_star_dotProduct_le _ _
    _ ≤ vnorm y * (1 * vnorm x) := by
        gcongr
        · exact vnorm_nonneg _
        · exact (vnorm_mulVec_le C x).trans (by gcongr; exact vnorm_nonneg _)
    _ = vnorm x * vnorm y := by ring

/-- The rank-one decomposition `X = ∑ⱼ σⱼ qⱼ eⱼ†`. -/
lemma eq_sum_vecMulVec (X : Matrix n n ℂ) :
    X = ∑ j, (svdσ Xᴴ j : ℂ) • vecMulVec (fun i => (svdQ Xᴴ)ᴴ i j)
      (star fun i => svdU Xᴴ i j) := by
  conv_lhs => rw [eq_svd_conjTranspose X]
  ext i k
  rw [Matrix.sum_apply]
  simp only [mul_apply, svdD, diagonal_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, conjTranspose_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Rank-one reduction.** A linear map that is bounded by `c` on the rank-one matrices `x y†`
with `‖x‖, ‖y‖ ≤ 1` satisfies `‖L X‖₁ ≤ c ‖X‖₁`. -/
lemma traceNorm_map_le_of_vecMulVec {n' : Type*} [Fintype n'] [DecidableEq n']
    (L : Matrix n n ℂ →ₗ[ℂ] Matrix n' n' ℂ) {c : ℝ}
    (h : ∀ x y : n → ℂ, vnorm x ≤ 1 → vnorm y ≤ 1 → traceNorm (L (vecMulVec x (star y))) ≤ c)
    (X : Matrix n n ℂ) : traceNorm (L X) ≤ c * traceNorm X := by
  conv_lhs => rw [eq_sum_vecMulVec X]
  rw [map_sum, traceNorm_eq_sum_svdσ X, Finset.mul_sum]
  refine (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (svdσ_nonneg _ j),
    mul_comm c]
  exact mul_le_mul_of_nonneg_left
    (h _ _ ((vnorm_col_le _ j).trans (l2_opNorm_svdQ_conjTranspose_le_one Xᴴ))
      ((vnorm_col_le _ j).trans (l2_opNorm_svdU_le_one Xᴴ))) (svdσ_nonneg _ j)

/-- **Hermitian dilation.** If `M` is Hermitian and `A`, `B` are isometries with orthogonal
ranges, then `2 ‖Aᴴ M B‖₁ ≤ ‖M‖₁`. This is the key step of Watrous, *The Theory of Quantum
Information*, Theorem 3.51. -/
lemma two_mul_traceNorm_le_of_isHermitian {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p n ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hAB : Aᴴ * B = 0)
    {M : Matrix p p ℂ} (hM : Mᴴ = M) : 2 * traceNorm (Aᴴ * M * B) ≤ traceNorm M := by
  obtain ⟨C, hC1, hC2, hC⟩ := exists_trace_mul_eq_traceNorm (Aᴴ * M * B)
  have hBA : Bᴴ * A = 0 := by
    rw [← conjTranspose_conjTranspose (Bᴴ * A), conjTranspose_mul, conjTranspose_conjTranspose,
      hAB, conjTranspose_zero]
  have hA' (Y : Matrix n p ℂ) : Aᴴ * (A * Y) = Y := by
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have hB' (Y : Matrix n p ℂ) : Bᴴ * (B * Y) = Y := by
    rw [← Matrix.mul_assoc, hB, Matrix.one_mul]
  have hAB' (Y : Matrix n p ℂ) : Aᴴ * (B * Y) = 0 := by
    rw [← Matrix.mul_assoc, hAB, Matrix.zero_mul]
  have hBA' (Y : Matrix n p ℂ) : Bᴴ * (A * Y) = 0 := by
    rw [← Matrix.mul_assoc, hBA, Matrix.zero_mul]
  have hC1' (Y : Matrix n p ℂ) : Cᴴ * (C * (Cᴴ * (C * Y))) = Cᴴ * (C * Y) := by
    rw [show Cᴴ * (C * (Cᴴ * (C * Y))) = Cᴴ * C * (Cᴴ * C) * Y by simp only [Matrix.mul_assoc],
      hC1, Matrix.mul_assoc]
  have hC2' (Y : Matrix n p ℂ) : C * (Cᴴ * (C * (Cᴴ * Y))) = C * (Cᴴ * Y) := by
    rw [show C * (Cᴴ * (C * (Cᴴ * Y))) = C * Cᴴ * (C * Cᴴ) * Y by simp only [Matrix.mul_assoc],
      hC2, Matrix.mul_assoc]
  obtain ⟨C', hC'⟩ : ∃ C', C' = B * C * Aᴴ + A * Cᴴ * Bᴴ := ⟨_, rfl⟩
  have hC'h : C'ᴴ = C' := by
    rw [hC']
    simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [add_comm]
  have hsq : C'ᴴ * C' = A * (Cᴴ * C) * Aᴴ + B * (C * Cᴴ) * Bᴴ := by
    rw [hC'h, hC']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hA', hB', hAB', hBA',
      Matrix.mul_zero, add_zero, zero_add]
  have hidem : C'ᴴ * C' * (C'ᴴ * C') = C'ᴴ * C' := by
    rw [hsq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hA', hB', hAB', hBA', hC1',
      hC2', Matrix.mul_zero, add_zero, zero_add]
  have hnorm : ‖C'‖ ≤ 1 := l2_opNorm_le_one_of_idem hidem
  have h1 : (B * C * Aᴴ * M).trace = (C * (Aᴴ * M * B)).trace := by
    calc (B * C * Aᴴ * M).trace = (B * (C * Aᴴ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (C * Aᴴ * M * B).trace := trace_mul_comm _ _
      _ = (C * (Aᴴ * M * B)).trace := by simp only [Matrix.mul_assoc]
  have h2 : (A * Cᴴ * Bᴴ * M).trace = (Cᴴ * (Aᴴ * M * B)ᴴ).trace := by
    calc (A * Cᴴ * Bᴴ * M).trace = (A * (Cᴴ * Bᴴ * M)).trace := by simp only [Matrix.mul_assoc]
      _ = (Cᴴ * Bᴴ * M * A).trace := trace_mul_comm _ _
      _ = (Cᴴ * (Aᴴ * M * B)ᴴ).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.mul_assoc]
  have h3 : (Cᴴ * (Aᴴ * M * B)ᴴ).trace = star (C * (Aᴴ * M * B)).trace := by
    rw [← conjTranspose_mul, trace_conjTranspose, trace_mul_comm]
  have htr : (C' * M).trace = 2 * (traceNorm (Aᴴ * M * B) : ℂ) := by
    rw [hC', Matrix.add_mul, trace_add, h1, h2, h3, hC, Complex.star_def, Complex.conj_ofReal]
    ring
  calc 2 * traceNorm (Aᴴ * M * B) = ‖(C' * M).trace‖ := by
        rw [htr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)]
        norm_num
    _ ≤ traceNorm M := norm_trace_mul_le_traceNorm hnorm M

end Variational

/-! ### Traceless Hermitian matrices -/

section Traceless

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For real numbers summing to zero, `2 ∑ fᵢ² ≤ (∑ |fᵢ|)²`. -/
lemma two_mul_sum_sq_le_sq_sum_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∑ i ∈ s, f i = 0) : 2 * ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, |f i|) ^ 2 := by
  have hf : ∀ i, f i = max (f i) 0 - max (-f i) 0 := fun i => by
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have habs : ∀ i, |f i| = max (f i) 0 + max (-f i) 0 := fun i => by
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hsq : ∀ i, f i ^ 2 = max (f i) 0 ^ 2 + max (-f i) 0 ^ 2 := fun i => by
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hab : ∑ i ∈ s, max (f i) 0 = ∑ i ∈ s, max (-f i) 0 := by
    have h' : ∑ i ∈ s, (max (f i) 0 - max (-f i) 0) = ∑ i ∈ s, f i :=
      Finset.sum_congr rfl fun i _ => (hf i).symm
    rw [Finset.sum_sub_distrib, h] at h'
    linarith
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i => max (f i) 0)
    fun i _ => le_max_right _ _
  have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i => max (-f i) 0)
    fun i _ => le_max_right _ _
  rw [Finset.sum_congr rfl fun i _ => hsq i, Finset.sum_congr rfl fun i _ => habs i,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← hab] at h2 ⊢
  nlinarith

/-- For a traceless Hermitian matrix, `2 ‖Y‖₂² ≤ ‖Y‖₁²`, i.e. `‖Y‖₂ ≤ ‖Y‖₁ / √2`. -/
lemma two_mul_hsNormSq_le_traceNorm_sq {Y : Matrix n n ℂ} (hY : Y.IsHermitian)
    (htr : Y.trace = 0) : 2 * hsNormSq Y ≤ traceNorm Y ^ 2 := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix n n ℂ, U = (hY.eigenvectorUnitary : Matrix n n ℂ) :=
    ⟨_, rfl⟩
  have hUU : Uᴴ * U = 1 := by rw [hUdef]; exact Unitary.coe_star_mul_self _
  have hUU' : U * Uᴴ = 1 := by rw [hUdef]; exact Unitary.coe_mul_star_self _
  have hspec : Y = U * diagonal (fun i => (hY.eigenvalues i : ℂ)) * Uᴴ := by
    conv_lhs => rw [hY.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [hUdef]
    rfl
  have hsum : ∑ i, hY.eigenvalues i = 0 := by
    have h := congrArg Complex.re hY.trace_eq_sum_eigenvalues
    rw [htr] at h
    simpa using h.symm
  have hhs : hsNormSq Y = ∑ i, hY.eigenvalues i ^ 2 := by
    have h : Yᴴ * Y = U * (diagonal (fun i => (hY.eigenvalues i : ℂ)) *
        diagonal (fun i => (hY.eigenvalues i : ℂ))) * Uᴴ := by
      rw [hY.eq]
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
    rw [hsNormSq, h, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      diagonal_mul_diagonal, trace_diagonal]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, sq]
  have habs : ∑ i, |hY.eigenvalues i| ≤ traceNorm Y := by
    obtain ⟨s, hs⟩ : ∃ s : n → ℂ, s = fun i => if 0 ≤ hY.eigenvalues i then 1 else -1 :=
      ⟨_, rfl⟩
    have hss : diagonal (star s) * diagonal s = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [hs]
      simp only [Pi.star_apply]
      split_ifs <;> simp
    have hC : (U * diagonal s * Uᴴ)ᴴ * (U * diagonal s * Uᴴ) = 1 := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal (star s)),
        hss, Matrix.one_mul, hUU']
    have htrC : (U * diagonal s * Uᴴ * Y).trace = ∑ i, ((|hY.eigenvalues i| : ℝ) : ℂ) := by
      calc (U * diagonal s * Uᴴ * Y).trace
          = (U * diagonal s * Uᴴ * (U * diagonal (fun i => (hY.eigenvalues i : ℂ)) * Uᴴ)).trace
            := by rw [← hspec]
        _ = (U * (diagonal s * diagonal (fun i => (hY.eigenvalues i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
        _ = (Uᴴ * (U * (diagonal s * diagonal (fun i => (hY.eigenvalues i : ℂ))))).trace :=
            trace_mul_comm _ _
        _ = ∑ i, ((|hY.eigenvalues i| : ℝ) : ℂ) := by
            rw [← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hs]
            by_cases h : 0 ≤ hY.eigenvalues i
            · simp [h, abs_of_nonneg h]
            · simp [h, abs_of_neg (not_le.mp h)]
    calc ∑ i, |hY.eigenvalues i| = (U * diagonal s * Uᴴ * Y).trace.re := by
          rw [htrC, ← Complex.ofReal_sum, Complex.ofReal_re]
      _ ≤ ‖(U * diagonal s * Uᴴ * Y).trace‖ := Complex.re_le_norm _
      _ ≤ traceNorm Y :=
          norm_trace_mul_le_traceNorm (l2_opNorm_le_one_of_conjTranspose_mul_self hC) Y
  have h1 := two_mul_sum_sq_le_sq_sum_abs Finset.univ hY.eigenvalues hsum
  rw [hhs]
  have h2 : (∑ i, |hY.eigenvalues i|) ^ 2 ≤ traceNorm Y ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) habs 2
  linarith

end Traceless

end OpenQuantumProblem37
