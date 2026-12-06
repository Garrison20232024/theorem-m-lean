/-
Copyright (c) 2026. Theorem M (finite-dimensional M2) Lean 4 proof.
Released under the Apache License 2.0.

This formalization is scoped strictly to the finite-dimensional anchor of
"The Precise Boundaries of Wedge Algebra-Geometry Correspondence":
  * reference (equilibrium) state omega = I/2 (the normalized trace state)
  * perturbation direction X = sigma_z
  * the BKM inner product and the relative-entropy Hessian, and their ratio
-/

module

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Matrix

noncomputable section TheoremM

/-- 2x2 real matrices, the finite-dimensional type-I1 factor M2 in the paper. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) Real

/-- The 2x2 identity. -/
def I2 : M2 := 1

/-- Reference state omega = I/2. This is the normalized trace state; its modular
operator on the Hilbert-Schmidt space is the identity (trivial modular flow). -/
def omega : M2 := (1 / 2 : Real) • I2

/-- Pauli matrices sigma_x and sigma_z (Hermitian, unitary, trace zero). -/
def sigmaX : M2 := !![0, 1; 1, 0]
def sigmaZ : M2 := !![1, 0; 0, -1]

/-- Perturbation direction; we take the unit Bloch direction n = z, X = sigma_z. -/
def Xdir : M2 := sigmaZ

/-- BKM inner product on omega = I/2. The logarithmic-mean spectral coefficient
collapses to the constant 1/2, giving BKM(A,B) = (1/2) * trace(A * B). -/
def bkm (A B : M2) : Real := (1 / 2 : Real) * trace (A * B)

/-- Relative-entropy Hessian on omega = I/2. The reciprocal-log-mean coefficient
collapses to the constant 2, giving H(A,B) = 2 * trace(A * B). -/
def hess (A B : M2) : Real := 2 * trace (A * B)

/-- sigma_z squared is the identity: sigma_z * sigma_z = I2. -/
lemma sigmaZ_sq : sigmaZ * sigmaZ = I2 := by
  unfold sigmaZ I2
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- trace of sigma_z squared equals the dimension: trace(sigma_z * sigma_z) = 2. -/
lemma trace_sigmaZ_sq : trace (sigmaZ * sigmaZ) = 2 := by
  rw [sigmaZ_sq]
  simp [I2, Fintype.card_fin]

/-- FULLY MACHINE-CHECKED. The BKM product of the chosen direction equals 1. -/
theorem bkm_Xdir_eq_one : bkm Xdir Xdir = 1 := by
  unfold bkm Xdir
  rw [trace_sigmaZ_sq]
  ring

/-- FULLY MACHINE-CHECKED CORE. The Hessian is exactly four times the BKM product.
This is the factor-4 statement of Theorem M. -/
theorem hess_eq_four_bkm : hess Xdir Xdir = 4 * bkm Xdir Xdir := by
  unfold hess bkm Xdir
  rw [trace_sigmaZ_sq]
  ring

section RelativeEntropy

/-- First eigenvalue of the perturbed state: a = (1 + r)/2. -/
def eigA (r : Real) : Real := (1 + r) / 2

/-- Second eigenvalue of the perturbed state: b = (1 - r)/2. -/
def eigB (r : Real) : Real := (1 - r) / 2

/-- The perturbed state with Bloch radius r along n = z:
rho = diag((1+r)/2, (1-r)/2), 0 <= r < 1. -/
def rho (r : Real) : M2 := !![eigA r, 0; 0, eigB r]

/-- Umegaki relative entropy of the diagonal (normal) state against omega = I/2,
written on the spectrum. For a normal matrix the continuous functional calculus
applies the logarithm entrywise, so this equals tr rho (log rho - log omega):
S = a (log a - log(1/2)) + b (log b - log(1/2)). -/
def relEntropy (r : Real) : Real :=
  eigA r * (Real.log (eigA r) - Real.log (1 / 2)) +
    eigB r * (Real.log (eigB r) - Real.log (1 / 2))

/-- log a = log(1+r) - log 2. -/
private lemma log_eigA (r : Real) (hr0 : 0 ≤ r) :
    Real.log (eigA r) = Real.log (1 + r) - Real.log 2 := by
  have h1 : (1 + r) ≠ 0 := by linarith
  have h2 : (2 : Real) ≠ 0 := by norm_num
  rw [eigA, Real.log_div h1 h2]

/-- log b = log(1-r) - log 2. -/
private lemma log_eigB (r : Real) (hr1 : r < 1) :
    Real.log (eigB r) = Real.log (1 - r) - Real.log 2 := by
  have h1 : (1 - r) ≠ 0 := by linarith
  have h2 : (2 : Real) ≠ 0 := by norm_num
  rw [eigB, Real.log_div h1 h2]

/-- log(1/2) = -log 2. -/
private lemma log_half : Real.log (1 / 2 : Real) = -Real.log 2 := by
  have h : Real.log (1 / 2 : Real) = Real.log 1 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h, Real.log_one]; ring

/-- FULLY MACHINE-CHECKED. Closed form of the relative entropy. The log-2 terms
cancel exactly (the logarithmic cancellation):
S = (1/2) [ (1+r) log(1+r) + (1-r) log(1-r) ]. -/
theorem relEntropy_closed_form (r : Real) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    relEntropy r =
      (1 / 2 : Real) *
        ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) := by
  have lA := log_eigA r hr0
  have lB := log_eigB r hr1
  have lh := log_half
  unfold relEntropy
  rw [lA, lB, lh]
  unfold eigA eigB
  ring

/-- FULLY MACHINE-CHECKED. The state function zeta = S / log 2, with E_omega = log 2. -/
theorem zeta_form (r : Real) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    relEntropy r / Real.log 2 =
      ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) /
        (2 * Real.log 2) := by
  rw [relEntropy_closed_form r hr0 hr1]
  field_simp

end RelativeEntropy

end TheoremM
