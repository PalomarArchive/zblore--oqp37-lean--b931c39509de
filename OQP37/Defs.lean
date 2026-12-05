/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Contains material copyright 2026 The Formal Conjectures Authors (see NOTICE).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore; the Formal Conjectures material by The Formal Conjectures Authors
-/
module

public import Mathlib

/-!
# Open Quantum Problem 37: the definitions

The definitions of Google DeepMind's Formal Conjectures file
`FormalConjectures/OpenQuantumProblems/37.lean` (pull request #8562 by yooeonwoo, at commit
`8c59fe3a811445023292c980a4fd25bbcf628d89`), copied character for character under its
Apache-2.0 licence; see `NOTICE`. The block between the markers is the same text as in
`Challenge.lean`.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix

noncomputable section

namespace OpenQuantumProblem37

-- BEGIN DEFINITIONS
section TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **trace norm** (Schatten $1$-norm) $\|X\|_1 = \operatorname{tr} \sqrt{X^\dagger X}$ of a
complex square matrix. Here `CFC.sqrt` is the positive semidefinite square root, so
`CFC.sqrt (Xᴴ * X)` is the absolute value $|X|$, whose trace is a nonnegative real number. -/
def traceNorm (X : Matrix n n ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

end TraceNorm

/-- A **superoperator** on a $d$-dimensional system: a linear map on the complex $d \times d$
matrices. -/
abbrev Superoperator (d : ℕ) := Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ

variable {d : ℕ}

/-- The superoperator $\Phi \otimes \mathrm{id}_m$ on
$\mathbb{C}^{d \times d} \otimes \mathbb{C}^{m \times m}$, the latter identified with the
matrices indexed by `Fin d × Fin m`. Writing
$X = \sum_{j_1, j_2} X_{j_1 j_2} \otimes |j_1\rangle\langle j_2|$ with blocks
$X_{j_1 j_2} \in \mathbb{C}^{d \times d}$, the map applies $\Phi$ to every block:
$$(\Phi \otimes \mathrm{id}_m)(X)_{(i_1, j_1), (i_2, j_2)} = \Phi(X_{j_1 j_2})_{i_1 i_2}.$$ -/
def tensorId (Φ : Superoperator d) (m : ℕ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ →ₗ[ℂ] Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ where
  toFun X := .of fun p q => Φ (X.submatrix (·, p.2) (·, q.2)) p.1 q.1
  map_add' X Y := by ext p q; simp [submatrix_add]
  map_smul' c X := by ext p q; simp [submatrix_smul]

/-- A superoperator $\Phi$ is **completely positive** if $\Phi \otimes \mathrm{id}_m$ maps
positive semidefinite matrices to positive semidefinite matrices for every $m$. -/
def IsCompletelyPositive (Φ : Superoperator d) : Prop :=
  ∀ (m : ℕ) (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
    X.PosSemidef → (tensorId Φ m X).PosSemidef

/-- A superoperator is **trace preserving** if $\operatorname{tr} \Phi(X) = \operatorname{tr} X$
for all $X$. -/
def IsTracePreserving (Φ : Superoperator d) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A **quantum channel** is a completely positive trace-preserving superoperator. -/
def IsQuantumChannel (Φ : Superoperator d) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- The **transposition map** $\Theta(X) = X^{\mathsf T}$ with respect to the standard basis. -/
def transposeMap (d : ℕ) : Superoperator d :=
  (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℂ ℂ).toLinearMap

/-- The **diamond norm** (completely bounded trace norm) of a superoperator $\Phi$ on
$\mathbb{C}^{d \times d}$:
$$\|\Phi\|_\diamond = \sup \{ \|(\Phi \otimes \mathrm{id}_d)(X)\|_1 : \|X\|_1 \le 1 \},$$
where $X$ ranges over the matrices on $\mathbb{C}^d \otimes \mathbb{C}^d$.

The ancilla has the same dimension $d$ as the system, as in [Wat18, Definition 3.43]. This
loses nothing: an ancilla of any other dimension $m$ gives at most $\|\Phi\|_\diamond$, see
`diamondNorm_stabilization`. The set whose supremum is taken is nonempty and bounded above,
see `bddAbove_diamondNorm`, so `sSup` is a genuine supremum.

Some authors, including [CL26], take the supremum only over density matrices $X$. For
Hermiticity-preserving $\Phi$ this gives the same value [Wat18, Theorem 3.51], and all
superoperators in the problem, namely $\Theta$, $\mathrm{id} - T$ and
$\Theta \circ (\mathrm{id} - T)$, are Hermiticity preserving. -/
def diamondNorm (Φ : Superoperator d) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    traceNorm X ≤ 1 ∧ traceNorm (tensorId Φ d X) = r}

/-- `IsSubmultiplicativityConstant α` states that the strengthened submultiplicativity
inequality
$$\|\Theta \circ (\mathrm{id} - T)\|_\diamond \le
  \alpha \, \|\Theta\|_\diamond \, \|\mathrm{id} - T\|_\diamond$$
holds with the constant $\alpha$ for all quantum channels $T$ on $\mathbb{C}^{d \times d}$ and
all dimensions $d$. -/
def IsSubmultiplicativityConstant (α : ℝ) : Prop :=
  ∀ (d : ℕ) (T : Superoperator d), IsQuantumChannel T →
    diamondNorm (transposeMap d ∘ₗ (LinearMap.id - T)) ≤
      α * diamondNorm (transposeMap d) * diamondNorm (LinearMap.id - T)
-- END DEFINITIONS

end OpenQuantumProblem37
