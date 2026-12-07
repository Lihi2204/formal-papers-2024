module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Işıl Arda Kösal, Murat
   Tosun, "Padovan and Perrin Hyperbolic Spinors", arXiv:2405.13163 (v1),
   https://arxiv.org/abs/2405.13163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_13163.MatricesAndDeterminants

/-!
# $(s,t)$-Padovan and $(s,t)$-Perrin Hyperbolic Spinors and Preprint Errata Counterexamples

This module formalizes Section 4 of İşbilir, Kösal, and Tosun (*Padovan and Perrin Hyperbolic
Spinors*, `arXiv:2405.13163v1`) and records machine-checked counterexamples for the typographical
sign and index misprints identified in `README.md#formalization-notes`:

* **Section 4 ($(s,t)$-Padovan and $(s,t)$-Perrin Hyperbolic Spinors, Definition 4 & Equations
  (44)–(47))**: Definitions of the $(s,t)$-Padovan and $(s,t)$-Perrin sequences (adopting
  initial values $(1, 1, 1)$ and $(3, 0, 2)$ where the preprint leaves them implicit, agreeing
  with Section 3 at $(s, t) = (1, 1)$), split quaternions $\widetilde{P}_n, \widetilde{R}_n$,
  and hyperbolic spinors $\widetilde{\psi}_n, \widetilde{\phi}_n$, proofs of their recurrence
  relations $\widetilde{\psi}_{n+3} = s \widetilde{\psi}_{n+1} + t \widetilde{\psi}_n$ and
  $\widetilde{\phi}_{n+3} = s \widetilde{\phi}_{n+1} + t \widetilde{\phi}_n$, and
  specialization to $(s, t) = (1, 1)$.
* **Preprint Discrepancy Counterexamples**: Explicit Lean counterexamples demonstrating each
  sign or index misprint in `arXiv:2405.13163v1` (Theorems 5, 7, 8, 9, 10, 11, 12, 18, and 21).
-/

public section

namespace Papers.arxiv_2405_13163

/-! ### 1. $(s,t)$-Padovan and $(s,t)$-Perrin Hyperbolic Spinors (Section 4) -/

section STGeneralization

variable {R : Type*} [CommRing R]

private def stStep (s t : R) : R × R × R → R × R × R
  | (a, b, c) => (b, c, s * b + t * a)

/-- The $(s,t)$-Padovan sequence $P^{(s,t)}_n$ ($n \in \mathbb{N}$) with initial values
$P^{(s,t)}_0 = P^{(s,t)}_1 = P^{(s,t)}_2 = 1$ and
$P^{(s,t)}_{n+3} = s P^{(s,t)}_{n+1} + t P^{(s,t)}_n$. -/
def stPadovan (s t : R) (n : ℕ) : R :=
  (((stStep s t)^[n]) (1, 1, 1)).1

/-- The $(s,t)$-Perrin sequence $R^{(s,t)}_n$ ($n \in \mathbb{N}$) with initial values
$R^{(s,t)}_0 = 3, R^{(s,t)}_1 = 0, R^{(s,t)}_2 = 2$ and
$R^{(s,t)}_{n+3} = s R^{(s,t)}_{n+1} + t R^{(s,t)}_n$. -/
def stPerrin (s t : R) (n : ℕ) : R :=
  (((stStep s t)^[n]) (3, 0, 2)).1

private lemma stStep_iterate_triple (s t : R) (init : R × R × R) (n : ℕ) :
    ((stStep s t)^[n + 1]) init =
      ((((stStep s t)^[n]) init).2.1, (((stStep s t)^[n]) init).2.2,
        s * (((stStep s t)^[n]) init).2.1 + t * (((stStep s t)^[n]) init).1) := by
  rw [Function.iterate_succ_apply']
  rcases ((stStep s t)^[n]) init with ⟨a, b, c⟩
  rfl

private lemma stStep_rec (s t : R) (init : R × R × R) (n : ℕ) :
    (((stStep s t)^[n + 3]) init).1 =
      s * (((stStep s t)^[n + 1]) init).1 + t * (((stStep s t)^[n]) init).1 := by
  have h1 := stStep_iterate_triple s t init n
  have h2 := stStep_iterate_triple s t init (n + 1)
  have h3 := stStep_iterate_triple s t init (n + 2)
  simp only [h1, h2, h3]

lemma stPadovan_recurrence (s t : R) (n : ℕ) :
    stPadovan s t (n + 3) = s * stPadovan s t (n + 1) + t * stPadovan s t n :=
  stStep_rec s t (1, 1, 1) n

lemma stPerrin_recurrence (s t : R) (n : ℕ) :
    stPerrin s t (n + 3) = s * stPerrin s t (n + 1) + t * stPerrin s t n :=
  stStep_rec s t (3, 0, 2) n

/-- The $n$-th $(s,t)$-Padovan split quaternion $\widetilde{P}_n$ (Definition 4). -/
def stPadovanSplitQuat (s t : R) (n : ℕ) : SplitQuaternion R :=
  ⟨stPadovan s t n, stPadovan s t (n + 1), stPadovan s t (n + 2), stPadovan s t (n + 3)⟩

/-- The $n$-th $(s,t)$-Perrin split quaternion $\widetilde{R}_n$ (Definition 4). -/
def stPerrinSplitQuat (s t : R) (n : ℕ) : SplitQuaternion R :=
  ⟨stPerrin s t n, stPerrin s t (n + 1), stPerrin s t (n + 2), stPerrin s t (n + 3)⟩

/-- Definition 4 (Equation (44)): the $n$-th $(s,t)$-Padovan hyperbolic spinor
$\widetilde{\psi}_n = f(\widetilde{P}_n)$. -/
def stPadovanSpinor (s t : R) (n : ℕ) : HyperbolicSpinor R :=
  splitQuatToSpinor (stPadovanSplitQuat s t n)

/-- Definition 4 (Equation (45)): the $n$-th $(s,t)$-Perrin hyperbolic spinor
$\widetilde{\phi}_n = f(\widetilde{R}_n)$. -/
def stPerrinSpinor (s t : R) (n : ℕ) : HyperbolicSpinor R :=
  splitQuatToSpinor (stPerrinSplitQuat s t n)

/-- Section 4 Recurrence Theorem (Equations (46)–(47)):
$\widetilde{\psi}_{n+3} = s \widetilde{\psi}_{n+1} + t \widetilde{\psi}_n$ and
$\widetilde{\phi}_{n+3} = s \widetilde{\phi}_{n+1} + t \widetilde{\phi}_n$. -/
theorem stPadovanSpinor_recurrence (s t : R) (n : ℕ) :
    stPadovanSpinor s t (n + 3) =
      s • stPadovanSpinor s t (n + 1) + t • stPadovanSpinor s t n := by
  simp only [stPadovanSpinor, stPadovanSplitQuat, splitQuatToSpinor_apply,
    rsmul_mkSpinor, rsmul_mkHyp, mkSpinor_add, mkHyp_add]
  refine mkSpinor_ext (mkHyp_ext ?_ ?_) (mkHyp_ext ?_ ?_)
  · exact stPadovan_recurrence s t n
  · exact stPadovan_recurrence s t (n + 3)
  · have h := stPadovan_recurrence s t (n + 1)
    rw [h]; ring
  · exact stPadovan_recurrence s t (n + 2)

theorem stPerrinSpinor_recurrence (s t : R) (n : ℕ) :
    stPerrinSpinor s t (n + 3) =
      s • stPerrinSpinor s t (n + 1) + t • stPerrinSpinor s t n := by
  simp only [stPerrinSpinor, stPerrinSplitQuat, splitQuatToSpinor_apply,
    rsmul_mkSpinor, rsmul_mkHyp, mkSpinor_add, mkHyp_add]
  refine mkSpinor_ext (mkHyp_ext ?_ ?_) (mkHyp_ext ?_ ?_)
  · exact stPerrin_recurrence s t n
  · exact stPerrin_recurrence s t (n + 3)
  · have h := stPerrin_recurrence s t (n + 1)
    rw [h]; ring
  · exact stPerrin_recurrence s t (n + 2)

lemma stPadovan_one_one (n : ℕ) :
    stPadovan (1 : R) 1 n = (padovan n : R) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [stPadovan, padovan_zero]
    | 1 => simp [stPadovan, stStep, padovan_one]
    | 2 => simp [stPadovan, stStep, padovan_two]
    | m + 3 =>
      rw [stPadovan_recurrence, one_mul, one_mul, padovan_recurrence, Int.cast_add,
        ih (m + 1) (by omega), ih m (by omega)]

lemma stPerrin_one_one (n : ℕ) :
    stPerrin (1 : R) 1 n = (perrin n : R) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [stPerrin, perrin_zero]
    | 1 => simp [stPerrin, stStep, perrin_one]
    | 2 => simp [stPerrin, stStep, perrin_two]
    | m + 3 =>
      rw [stPerrin_recurrence, one_mul, one_mul, perrin_recurrence, Int.cast_add,
        ih (m + 1) (by omega), ih m (by omega)]

/-- Specialization at $(s, t) = (1, 1)$ recovers the Padovan and Perrin hyperbolic spinors
$\psi_n$ and $\phi_n$. -/
theorem stPadovanSpinor_one_one (n : ℕ) :
    stPadovanSpinor (1 : R) 1 n = padovanSpinor R n := by
  rw [stPadovanSpinor, stPadovanSplitQuat, splitQuatToSpinor_apply, padovanSpinor_eq,
    stPadovan_one_one, stPadovan_one_one, stPadovan_one_one, stPadovan_one_one]

theorem stPerrinSpinor_one_one (n : ℕ) :
    stPerrinSpinor (1 : R) 1 n = perrinSpinor R n := by
  rw [stPerrinSpinor, stPerrinSplitQuat, splitQuatToSpinor_apply, perrinSpinor_eq,
    stPerrin_one_one, stPerrin_one_one, stPerrin_one_one, stPerrin_one_one]

end STGeneralization

/-! ### 2. Machine-Checked Counterexamples for Source Preprint Errata -/

section ErrataCounterexamples

open Finset

/-- Counterexample for Theorem 21 (`ss`, `sss`): the second component $-1 + j$ of $\psi_0$
and the first component $3 + 3j$ of $\phi_0$ are non-invertible zero divisors in
`SplitComplex ℚ`, so $1 / \psi_0$ and $1 / \phi_0$ do not exist in `SplitComplex ℚ`
(nor in any ring of characteristic $0$). -/
theorem erratum_padovan_perrin_zero_not_isUnit :
    ¬ IsUnit (padovanSpinor ℚ 0 1) ∧ ¬ IsUnit (perrinSpinor ℚ 0 0) := by
  constructor
  · rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
    have hre : (padovanSpinor ℚ 0 1).re = -1 := by simp [padovanSpinor_zero]
    have him : (padovanSpinor ℚ 0 1).im = 1 := by simp [padovanSpinor_zero]
    rw [hre, him]; norm_num
  · rw [SplitComplex.isUnit_iff_re_sq_sub_im_sq_isUnit]
    have hre : (perrinSpinor ℚ 0 0).re = 3 := by simp [perrinSpinor_zero]
    have him : (perrinSpinor ℚ 0 0).im = 3 := by simp [perrinSpinor_zero]
    rw [hre, him]; norm_num

/-- Counterexample for Theorem 5 (c) (`th-5-1`): at $n = 0$, the first component of
$\psi_0 + \tilde{\psi}_0$ has real part $P_0 - P_2 = 0$, whereas the printed RHS has
real part $P_0 + P_2 = 2$ (which belongs to $\psi_0 - \tilde{\psi}_0$). -/
theorem erratum_th5_1_c_counterexample :
    (padovanSpinorZ ℤ 0 + cartanConjSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (padovanZ 0 + padovanZ 2) (padovanZ 3 + padovanZ 1) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  rw [cartanConjSpinor_padovanSpinorZ] at hre
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, padovanSpinorZ_eq,
    mkSpinor_zero, mkHyp_re, Int.cast_id] at hre
  change padovanZ 0 + -(padovanZ 2) = padovanZ 0 + padovanZ 2 at hre
  rw [padovanZ_zero, padovanZ_two] at hre
  omega

/-- Counterexample for Theorem 7 (a) (`th-6`): at $n = 0$, the second component of
$\psi_0^* + \overline{\psi}_0$ is $-2j$, not $+2 P_2 j = 2j$. -/
theorem erratum_th6_a_counterexample :
    (padovanSpinorQuatConjZ ℤ 0 + conjSpinor (padovanSpinorZ ℤ 0)) 1 ≠
      (2 : ℤ) • mkHyp (0 : ℤ) (padovanZ 2) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.add_apply, QuadraticAlgebra.im_add, padovanSpinorQuatConjZ_eq,
    conjSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_im, Int.cast_id, rsmul_mkHyp] at him
  change -(padovanZ 2) + -(padovanZ 2) = 2 * padovanZ 2 at him
  rw [padovanZ_two] at him
  omega

/-- Counterexample for Theorem 8 (d) (`th-6-1`): at $n = 0$, the first component of
$\phi_0^* + \tilde{\phi}_0$ has real part $R_0 - R_2 = 1$, whereas the printed RHS has
real part $R_0 + R_2 = 5$ (which belongs to $\phi_0^* - \tilde{\phi}_0$). -/
theorem erratum_th6_1_d_counterexample :
    (perrinSpinorQuatConjZ ℤ 0 + cartanConjSpinor (perrinSpinorZ ℤ 0)) 0 ≠
      mkHyp (perrinZ 0 + perrinZ 2) (-(perrinZ 3 - perrinZ 1)) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, perrinSpinorQuatConjZ_eq,
    cartanConjSpinor_perrinSpinorZ, mkSpinor_zero, mkHyp_re] at hre
  change perrinZ 0 + -(perrinZ 2) = perrinZ 0 + perrinZ 2 at hre
  rw [perrinZ_zero, perrinZ_two] at hre
  omega

/-- Counterexample for Theorem 9 (a) (`th-7`): at $n = 0$, the first component of
$\psi_0^* + \check{\psi}_0$ has $j$-coefficient $P_2 - P_3 = -1$, not $+P_5 = 3$. -/
theorem erratum_th7_a_counterexample :
    (padovanSpinorQuatConjZ ℤ 0 + mateSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (padovanZ 3) (padovanZ 5) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.add_apply, QuadraticAlgebra.im_add, padovanSpinorQuatConjZ_eq,
    mateSpinor_padovanSpinorZ, mkSpinor_zero, mkHyp_im, Int.cast_id] at him
  change -(padovanZ 3) + padovanZ 2 = padovanZ 5 at him
  rw [padovanZ_two, padovanZ_three, padovanZ_five] at him
  omega

/-- Counterexample for Theorem 9 (c) (`th-7`): at $n = 0$, the second component of
$\psi_0^* - \check{\psi}_0$ has $j$-coefficient $+(P_3 - P_2) = 1$, whereas the printed RHS
writes $-(P_3 - P_2) = -1$. -/
theorem erratum_th7_c_counterexample :
    (padovanSpinorQuatConjZ ℤ 0 - mateSpinor (padovanSpinorZ ℤ 0)) 1 ≠
      mkHyp (padovanZ 1 - padovanZ 0) (-(padovanZ 3 - padovanZ 2)) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.sub_apply, QuadraticAlgebra.im_sub, padovanSpinorQuatConjZ_eq,
    mateSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_im] at him
  change -(padovanZ 2) - -(padovanZ 3) = -(padovanZ 3 - padovanZ 2) at him
  rw [padovanZ_two, padovanZ_three] at him
  omega

/-- Counterexample for Theorem 10 (a) (`th-8-1`): at $n = 0$, the second component of
$\overline{\psi}_0 + \tilde{\psi}_0$ has real part $+P_0 = 1$, not $-P_0 = -1$. -/
theorem erratum_th8_1_a_counterexample :
    (conjSpinor (padovanSpinorZ ℤ 0) + cartanConjSpinor (padovanSpinorZ ℤ 0)) 1 ≠
      mkHyp (-(padovanZ 0)) (-((padovanZ 2) + padovanZ 0)) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, conjSpinor_padovanSpinorZ,
    cartanConjSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_re, Int.cast_id] at hre
  change -(padovanZ 1) + padovanZ 3 = -(padovanZ 0) at hre
  rw [padovanZ_zero, padovanZ_one, padovanZ_three] at hre
  omega

/-- Counterexample for Theorem 10 (c) (`th-8-1`): at $n = 0$, the first component of
$\overline{\psi}_0 + \tilde{\psi}_0$ has real part $P_0 - P_2 = 0$, whereas the printed RHS
has real part $P_0 + P_2 = 2$ (which belongs to $\overline{\psi}_0 - \tilde{\psi}_0$). -/
theorem erratum_th8_1_c_counterexample :
    (conjSpinor (padovanSpinorZ ℤ 0) + cartanConjSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (padovanZ 0 + padovanZ 2) (-(padovanZ 0)) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, conjSpinor_padovanSpinorZ,
    cartanConjSpinor_padovanSpinorZ, mkSpinor_zero, mkHyp_re] at hre
  change padovanZ 0 + -(padovanZ 2) = padovanZ 0 + padovanZ 2 at hre
  rw [padovanZ_zero, padovanZ_two] at hre
  omega

/-- Counterexample for Theorem 11 (a) (`th-8-2`): at $n = 0$, the second component of
$\tilde{\psi}_0 + \check{\psi}_0$ has $j$-coefficient $-(P_0 + P_3) = -3$, not $-P_1 = -1$. -/
theorem erratum_th8_2_a_counterexample :
    (cartanConjSpinor (padovanSpinorZ ℤ 0) + mateSpinor (padovanSpinorZ ℤ 0)) 1 ≠
      mkHyp ((padovanZ 3) + padovanZ 0) (-(padovanZ 1)) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.add_apply, QuadraticAlgebra.im_add, cartanConjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_im, Int.cast_id] at him
  change -(padovanZ 0) + -(padovanZ 3) = -(padovanZ 1) at him
  rw [padovanZ_zero, padovanZ_one, padovanZ_three] at him
  omega

/-- Counterexample for Theorem 11 (c) (`th-8-2`): at $n = 0$, the first component of
$\tilde{\psi}_0 + \check{\psi}_0$ has real part $P_1 - P_2 = 0$, whereas the printed RHS
has real part $-P_4 = -2$ (which belongs to $\tilde{\psi}_0 - \check{\psi}_0$). -/
theorem erratum_th8_2_c_counterexample :
    (cartanConjSpinor (padovanSpinorZ ℤ 0) + mateSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (-(padovanZ 4)) (-(padovanZ 4)) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, cartanConjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_zero, mkHyp_re] at hre
  change -(padovanZ 2) + padovanZ 1 = -(padovanZ 4) at hre
  rw [padovanZ_one, padovanZ_two, padovanZ_four] at hre
  omega

/-- Counterexample for Theorem 11 (c) (`th-8-2`) RHS sign: even for $\tilde{\psi}_0 -
\check{\psi}_0$, the second component has $j$-coefficient $+P_1 = 1$, whereas the printed RHS
writes $-P_1 = -1$. -/
theorem erratum_th8_2_c_rhs_counterexample :
    (cartanConjSpinor (padovanSpinorZ ℤ 0) - mateSpinor (padovanSpinorZ ℤ 0)) 1 ≠
      mkHyp (padovanZ 1) (-(padovanZ 1)) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.sub_apply, QuadraticAlgebra.im_sub, cartanConjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_im] at him
  change -(padovanZ 0) - -(padovanZ 3) = -(padovanZ 1) at him
  rw [padovanZ_zero, padovanZ_one, padovanZ_three] at him
  omega

/-- Counterexample for Theorem 12 (a) (`th-8`): at $n = 0$, the first component of
$\overline{\psi}_0 - \check{\psi}_0$ is $(P_0 - P_1) - P_5 j = -3j$,
not $-P_4 - P_4 j = -2 - 2j$. -/
theorem erratum_th8_a_counterexample :
    (conjSpinor (padovanSpinorZ ℤ 0) - mateSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (-(padovanZ 4)) (-(padovanZ 4)) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.sub_apply, QuadraticAlgebra.re_sub, conjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_zero, mkHyp_re, Int.cast_id] at hre
  change padovanZ 0 - padovanZ 1 = -(padovanZ 4) at hre
  rw [padovanZ_zero, padovanZ_one, padovanZ_four] at hre
  omega

/-- Counterexample for Theorem 12 (c) (`th-8`): at $n = 0$, the first component of
$\overline{\psi}_0 + \check{\psi}_0$ has real part $P_0 + P_1 = 2$, whereas the printed RHS
has real part $-P_2 + P_1 = 0$. -/
theorem erratum_th8_c_counterexample :
    (conjSpinor (padovanSpinorZ ℤ 0) + mateSpinor (padovanSpinorZ ℤ 0)) 0 ≠
      mkHyp (-padovanZ 2 + padovanZ 1) (padovanZ 2 - padovanZ 1) := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Pi.add_apply, QuadraticAlgebra.re_add, conjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_zero, mkHyp_re] at hre
  change padovanZ 0 + padovanZ 1 = -padovanZ 2 + padovanZ 1 at hre
  rw [padovanZ_zero, padovanZ_one, padovanZ_two] at hre
  omega

/-- Counterexample for Theorem 12 (c) (`th-8`) second component: at $n = 1$, the second
component of $\overline{\psi}_1 + \check{\psi}_1$ has $j$-coefficient $-P_6 = -4$, whereas
the printed RHS writes $-(P_1 + P_4) = -3$. -/
theorem erratum_th8_c_snd_counterexample :
    (conjSpinor (padovanSpinorZ ℤ 1) + mateSpinor (padovanSpinorZ ℤ 1)) 1 ≠
      mkHyp (padovanZ 4 + padovanZ 1) (-(padovanZ 1 + padovanZ 4)) := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  simp only [Pi.add_apply, QuadraticAlgebra.im_add, conjSpinor_padovanSpinorZ,
    mateSpinor_padovanSpinorZ, mkSpinor_one, mkHyp_im] at him
  change -(padovanZ (1 + 2)) + -(padovanZ (1 + 3)) = -(padovanZ 1 + padovanZ 4) at him
  have e3 : (1 + 2 : ℤ) = 3 := rfl
  have e4 : (1 + 3 : ℤ) = 4 := rfl
  rw [e3, e4, padovanZ_one, padovanZ_three, padovanZ_four] at him
  omega

/-- Counterexample for Theorem 18 (c) expanded matrix: at $m = 0$, the first component of
$\sum_{n=0}^{0} \psi_{2n+1} = \psi_1 = 1 + 2j$ does not equal
$(P_2 + P_5 j) - (1 + 3j) = 0 + 0j$. -/
theorem erratum_thm18_c_expanded_counterexample :
    (∑ n ∈ range 1, padovanSpinor ℤ (2 * n + 1)) 0 ≠
      mkHyp (padovan 2) (padovan 5) - mkHyp 1 3 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, padovanSpinor_one,
    mkSpinor_zero, mkHyp_sub, mkHyp_re] at hre
  change (1 : ℤ) = padovan 2 - 1 at hre
  rw [padovan_two] at hre
  omega

end ErrataCounterexamples

end Papers.arxiv_2405_13163
