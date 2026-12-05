/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP37

/-!
# Open Quantum Problem 37, proved

The four statements of `Challenge.lean`, with the same text, proved by the library: stabilization
of the diamond norm in `OQP37.Stabilization`, and the theorem of Cha and Lee
(arXiv:2602.17748), with the positive answer to Open Quantum Problem 37, in `OQP37.ChaLee`. The
definitions are those of `OQP37.Defs`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

variable {d : ℕ}

/-- **Stabilization** of the diamond norm [Wat18, Theorem 3.46]: an ancilla of arbitrary
dimension $m$ does not give more than the ancilla of dimension $d$ used in the definition. -/
theorem diamondNorm_stabilization (Φ : Superoperator d) (m : ℕ)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    traceNorm (tensorId Φ m X) ≤ diamondNorm Φ * traceNorm X :=
  traceNorm_tensorId_le_diamondNorm_mul Φ m X

/-- Cha and Lee [CL26, Theorem 1]: the constant $1/\sqrt 2$ is admissible. -/
theorem stronger_submultiplicativity_diamond_norm.variants.inv_sqrt_two :
    IsSubmultiplicativityConstant (1 / √2) :=
  isSubmultiplicativityConstant_inv_sqrt_two

/-- Cha and Lee [CL26, Remark 1]: the bound with $\alpha = 1/\sqrt 2$ holds for every
Hermiticity-preserving and trace-annihilating superoperator $\Psi$ in place of
$\mathrm{id} - T$. -/
theorem stronger_submultiplicativity_diamond_norm.variants.hermitian_preserving (d : ℕ)
    (Ψ : Superoperator d) (hherm : ∀ X, Ψ Xᴴ = (Ψ X)ᴴ) (htr : ∀ X, (Ψ X).trace = 0) :
    diamondNorm (transposeMap d ∘ₗ Ψ) ≤
      1 / √2 * diamondNorm (transposeMap d) * diamondNorm Ψ :=
  diamondNorm_transposeMap_comp_le d Ψ hherm htr

/-- **Open Quantum Problem 37.** There is an absolute constant $\alpha < 1$, namely
$\alpha = 1/\sqrt 2$, with
$\|\Theta \circ (\mathrm{id} - T)\|_\diamond \le
  \alpha \, \|\Theta\|_\diamond \, \|\mathrm{id} - T\|_\diamond$ for all quantum channels $T$. -/
theorem stronger_submultiplicativity_diamond_norm :
    ∃ α < 1, IsSubmultiplicativityConstant α :=
  exists_isSubmultiplicativityConstant_lt_one

end OpenQuantumProblem37
