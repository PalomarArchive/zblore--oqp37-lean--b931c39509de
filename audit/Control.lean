/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Contains material copyright 2026 The Formal Conjectures Authors (see NOTICE).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore; the Formal Conjectures material by The Formal Conjectures Authors
-/
module

public import OQP37

/-!
# Controls

Direct checks of the definitions, not using the four theorems. All but the last are Formal
Conjectures' own tests, with the API lemmas and the definition `conjMap` they need, from
`FormalConjectures/OpenQuantumProblems/37.lean` (pull request #8562, commit `8c59fe3a`,
Apache-2.0; see `NOTICE`), with the `category` attributes removed.

* `tensorId_id`, `tensorId_kronecker`: `tensorId Φ m` is `Φ ⊗ id_m`; on `A ⊗ B` it gives
  `Φ A ⊗ B`.
* `isQuantumChannel_id`, `isQuantumChannel_conjMap`: the identity and unitary conjugations are
  quantum channels, so `IsSubmultiplicativityConstant` quantifies over a nonempty class.
* `diamondNorm_id`: `‖id‖_⋄ = 1` in every positive dimension.
* `IsSubmultiplicativityConstant.pos`: every admissible constant is positive, so the inequality of
  the problem is not vacuous (witness: the qubit channel `ρ ↦ ZρZ`).
* `hermitian_preserving_hypotheses`: the hypotheses of
  `stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving` are met by a nonzero
  map, `Ψ = id - (ρ ↦ ZρZ)` on a qubit.
-/

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37.Control

open OpenQuantumProblem37

variable {d : ℕ}

/-- $\mathrm{id} \otimes \mathrm{id}_m = \mathrm{id}$. -/
lemma tensorId_id (m : ℕ) : tensorId (LinearMap.id : Superoperator d) m = LinearMap.id := by
  ext X p q
  simp

/-- On elementary tensors, $(\Phi \otimes \mathrm{id}_m)(A \otimes B) = \Phi(A) \otimes B$.
Since elementary tensors span, this characterizes `tensorId Φ m` among linear maps. -/
theorem tensorId_kronecker (Φ : Superoperator d) (m : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) : tensorId Φ m (A ⊗ₖ B) = Φ A ⊗ₖ B := by
  ext p q
  have h : (A ⊗ₖ B).submatrix (·, p.2) (·, q.2) = B p.2 q.2 • A := by
    ext a b
    simp [mul_comm]
  simp [h, mul_comm]

/-- The identity is a quantum channel. -/
theorem isQuantumChannel_id : IsQuantumChannel (LinearMap.id : Superoperator d) :=
  ⟨fun m X hX => by simpa [tensorId_id] using hX, fun _ => rfl⟩

/-- Conjugation $X \mapsto U X U^\dagger$ by a matrix $U$. For unitary $U$ this is the unitary
channel implemented by $U$. -/
def conjMap (U : Matrix (Fin d) (Fin d) ℂ) : Superoperator d where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp

/-- The value of the conjugation map. -/
@[simp] lemma conjMap_apply (U X : Matrix (Fin d) (Fin d) ℂ) : conjMap U X = U * X * Uᴴ := rfl

/-- Tensoring a conjugation with the identity is the conjugation by $U \otimes 1$. -/
lemma tensorId_conjMap (U : Matrix (Fin d) (Fin d) ℂ) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    tensorId (conjMap U) m X = (U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * X * (U ⊗ₖ 1)ᴴ := by
  ext p q
  simp [mul_apply, Fintype.sum_prod_type, one_apply, apply_ite, ite_mul]

/-- Unitary conjugations are quantum channels. -/
theorem isQuantumChannel_conjMap {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1) :
    IsQuantumChannel (conjMap U) :=
  ⟨fun m X hX => by rw [tensorId_conjMap]; exact hX.mul_mul_conjTranspose_same _,
    fun X => by rw [conjMap_apply, trace_mul_cycle, hU, one_mul]⟩

/-- The diamond norm of the identity is $1$ in every positive dimension. -/
theorem diamondNorm_id [NeZero d] : diamondNorm (LinearMap.id : Superoperator d) = 1 := by
  have h : traceNorm (((Fintype.card (Fin d × Fin d) : ℂ)⁻¹) •
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) = 1 := by
    rw [traceNorm_smul, traceNorm_of_conjTranspose_mul_self_eq_one (by simp), norm_inv,
      Complex.norm_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  refine IsGreatest.csSup_eq ⟨⟨_, h.le, by rw [tensorId_id]; exact h⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  simpa [tensorId_id] using hX

/-- Admissible constants are positive, so the inequality of the problem is not vacuous. The
witness is the qubit channel $T(\rho) = Z \rho Z$ with $Z = \operatorname{diag}(1, -1)$, for
which $\Theta \circ (\mathrm{id} - T)$ does not vanish. -/
theorem IsSubmultiplicativityConstant.pos {α : ℝ} (hα : IsSubmultiplicativityConstant α) :
    0 < α := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, diagonal_conjTranspose]
  have key := hα 2 (conjMap U) (isQuantumChannel_conjMap hU)
  set Ξ : Superoperator 2 := transposeMap 2 ∘ₗ (LinearMap.id - conjMap U)
  set X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.single 0 1 1 ⊗ₖ 1 with hX
  have hne : tensorId Ξ 2 X ≠ 0 := by
    rw [hX, tensorId_kronecker]
    intro h
    have := congrFun (congrFun h (1, 0)) (0, 0)
    simp [Ξ, U, diagonal_conjTranspose] at this
  have hpos : 0 < traceNorm (tensorId Ξ 2 X) :=
    (traceNorm_nonneg _).lt_of_ne' (mt traceNorm_eq_zero_iff.mp hne)
  have hle := traceNorm_tensorId_le Ξ X
  by_contra hα'
  have hL : diamondNorm Ξ ≤ 0 := key.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hα') (diamondNorm_nonneg _)) (diamondNorm_nonneg _))
  rw [le_antisymm hL (diamondNorm_nonneg _), zero_mul] at hle
  exact hpos.not_ge hle

/-- The hypotheses of `stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving`
hold for the nonzero qubit map `Ψ = id - (ρ ↦ ZρZ)`: it preserves Hermiticity and kills traces. -/
theorem hermitian_preserving_hypotheses :
    let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    let Ψ : Superoperator 2 := LinearMap.id - conjMap U
    (∀ X, Ψ Xᴴ = (Ψ X)ᴴ) ∧ (∀ X, (Ψ X).trace = 0) ∧ Ψ ≠ 0 := by
  intro U Ψ
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, diagonal_conjTranspose]
  refine ⟨fun X => ?_, fun X => ?_, fun h => ?_⟩
  · simp [Ψ, conjTranspose_mul, Matrix.mul_assoc]
  · simp [Ψ, trace_sub, trace_mul_cycle, hU]
  · have := congrFun (congrFun (LinearMap.congr_fun h (Matrix.single 0 1 1)) 0) 1
    simp [Ψ, U, diagonal_conjTranspose, mul_apply, Fin.sum_univ_two, single_apply] at this

end OpenQuantumProblem37.Control
