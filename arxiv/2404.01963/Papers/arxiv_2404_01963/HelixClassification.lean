module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Montaldo, Andrea Ratto,
   "Triharmonic curves in the 3-dimensional Sol space", arXiv:2404.01963,
   https://arxiv.org/abs/2404.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01963.TriharmonicFrenet

import Mathlib.Topology.Connected.Basic

/-!
# Classification of Proper Triharmonic Frenet Helices in Sol

This module formalizes Sections 3 and 4 (`\label{sec-results}` and `\label{Sec-proofs}`) of
Montaldo and Ratto, `arXiv:2404.01963` (v1), classifying proper triharmonic Frenet helices in the
3-dimensional Riemannian manifold $\mathrm{Sol}$.

## Main declarations

* **Frenet helices (`\label{Def-helix}`)**: `IsSolFrenetHelixOn` and `IsSolFrenetHelix`, with
  reduced tritension equations `triharmonicEqT_of_helix`, `triharmonicEqN_of_helix`
  (`\label{Tau3-EqNbis}`), and `triharmonicEqB_of_helix` (`\label{Tau3-EqBbis}`).
* **Vertical frame rigidity (`\label{Th-N3=0}`)**:
  `IsSolFrenetHelixOn.frameCoord3_solPrincipalNormal_eq_zero` ($N_3 \equiv 0$) and
  `IsSolFrenetHelixOn.const_frameCoord3_of_isPreconnected` ($T_3$ and $B_3$ constant).
* **Explicit exponential helix family (`\label{T3N3B3}`–`\label{parametrizations-c2}`)**:
  `frameCoord3_solPrincipalNormal_eq`, `frameCoord3_solBinormal_eq`, `expHelix`, and the ODE
  integration theorem `IsSolFrenetHelixOn.eqOn_expHelix_of_frameCoord3_eq`.
* **Canonical helices and Theorem `\ref{Th-main-Existence}`**:
  `not_isProperTriharmonicHelixWithin` and `not_isProperTriharmonicHelix` (showing that no
  Frenet helix in `Sol` is proper triharmonic under `\label{3-harmonicity-curves}`).

## Formalization notes

* In Section 3 (Theorem 3.2, line 318) and Section 4 (lines 470 and 496),
  `arXiv:2404.01963` (v1) states that proper triharmonic Frenet helices exist for both
  $(a, b) = (1/2, 1/2)$ and $(a, b) = (1/2, -1/2)$. Because $B = T \times N$ locks
  $B_3 T_3 = -\sigma_x \sigma_y a$ (always opposite in sign to $b = \sigma_x \sigma_y (1 - c_1^2)$),
  no Frenet helix in `Sol` is proper triharmonic under Eq. (2.11) (`not_isProperTriharmonicHelix`):
  both `canonicalHelixPlus` ($b = 1/2$) and `canonicalHelixMinus` ($b = -1/2$) satisfy
  $\tau_3(\gamma_\pm)(s) = \frac{1}{4} N(s) \neq 0$ (`curveTritension_canonicalHelixPlus_eq`,
  `curveTritension_canonicalHelixMinus_eq`). Reversing the sign of the second curvature term
  recovers the $(1/2, \pm 1/2)$ classification up to isometries of `Sol`
  (`exists_isProperTriharmonicHelixWithFlippedCurvatureSign_iff` in `CanonicalHelices.lean`).
-/

public section

open Bundle CovariantDerivative Filter Manifold Polynomial Real Set TauCeti TauCeti.Manifold
  TauCeti.Sol
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2404_01963

/-! ### 1. Frenet helices (`\label{Def-helix}`) and reduced tritension equations -/

/-- A **Frenet helix** (`\label{Def-helix}`) on an open parameter set $U \subseteq \mathbb{R}$ in
`Sol`: a Frenet curve with constant geodesic curvature $\kappa(s) = a > 0$ and constant torsion
$\tau(s) = b$ on $U$. -/
structure IsSolFrenetHelixOn (γ : ℝ → Sol) (U : Set ℝ) (a b : ℝ) : Prop where
  /-- The underlying curve is a Frenet curve on $U$. -/
  frenet : IsSolFrenetCurveOn γ U
  /-- The constant geodesic curvature $a$ is strictly positive. -/
  curvature_pos_const : 0 < a
  /-- Geodesic curvature is identically equal to $a$ on $U$. -/
  curvature_eq : ∀ s ∈ U, solGeodesicCurvature γ U s = a
  /-- Torsion is identically equal to $b$ on $U$. -/
  torsion_eq : ∀ s ∈ U, solTorsion γ U s = b

/-- Global Frenet helix on all of $\mathbb{R}$. -/
@[expose] def IsSolFrenetHelix (γ : ℝ → Sol) (a b : ℝ) : Prop :=
  IsSolFrenetHelixOn γ Set.univ a b

private lemma deriv_eq_zero_of_constOn_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ}
    (hf : ∀ s ∈ U, f s = c) {s : ℝ} (hs : s ∈ U) : deriv f s = 0 := by
  have hev : f =ᶠ[𝓝 s] fun _ ↦ c := Filter.eventually_of_mem (hU.mem_nhds hs) hf
  rw [hev.deriv_eq, deriv_const']

private lemma iteratedDeriv_eq_zero_of_constOn_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ}
    (hf : ∀ s ∈ U, f s = c) (k : ℕ) {s : ℝ} (hs : s ∈ U) :
    iteratedDeriv (k + 1) f s = 0 := by
  induction k generalizing s with
  | zero =>
    rw [iteratedDeriv_one]
    exact deriv_eq_zero_of_constOn_open hU hf hs
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact deriv_eq_zero_of_constOn_open hU (fun r hr ↦ ih hr) hs

/-- Along a Frenet helix, `triharmonicEqT` (`\label{Tau3-EqT}`) vanishes identically. -/
theorem IsSolFrenetHelixOn.triharmonicEqT_eq_zero {γ : ℝ → Sol} {U : Set ℝ} {a b : ℝ}
    (hγ : IsSolFrenetHelixOn γ U a b) {s : ℝ} (hs : s ∈ U) :
    triharmonicEqT γ U s = 0 := by
  rw [triharmonicEqT_def]
  simp only [deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq hs,
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 1 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 2 hs]
  ring

/-- Along a Frenet helix, `triharmonicEqN` reduces to (`\label{Tau3-EqNbis}`):
$a [a^4 - 2 a b B_3 T_3 + (2 a^2 + b^2)(1 + b^2 - 2 B_3^2)]$. -/
theorem IsSolFrenetHelixOn.triharmonicEqN_eq {γ : ℝ → Sol} {U : Set ℝ} {a b : ℝ}
    (hγ : IsSolFrenetHelixOn γ U a b) {s : ℝ} (hs : s ∈ U) :
    let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
    let B3 := frameCoord3 (γ s) (solBinormal γ U s)
    triharmonicEqN γ U s =
      a * (a ^ 4 - 2 * a * b * B3 * T3 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2)) := by
  rw [triharmonicEqN_def]
  simp only [hγ.curvature_eq s hs, hγ.torsion_eq s hs,
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq hs,
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 1 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 3 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq 1 hs]
  ring

/-- Along a Frenet helix, `triharmonicEqB` reduces to (`\label{Tau3-EqBbis}`):
$2 a N_3 (2 a^2 B_3 + b^2 B_3 + a b T_3)$. -/
theorem IsSolFrenetHelixOn.triharmonicEqB_eq {γ : ℝ → Sol} {U : Set ℝ} {a b : ℝ}
    (hγ : IsSolFrenetHelixOn γ U a b) {s : ℝ} (hs : s ∈ U) :
    let T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
    let N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
    let B3 := frameCoord3 (γ s) (solBinormal γ U s)
    triharmonicEqB γ U s = 2 * a * N3 * (2 * a ^ 2 * B3 + b ^ 2 * B3 + a * b * T3) := by
  rw [triharmonicEqB_def]
  simp only [hγ.curvature_eq s hs, hγ.torsion_eq s hs,
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq hs,
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 1 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.curvature_eq 2 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq 1 hs,
    iteratedDeriv_eq_zero_of_constOn_open hγ.frenet.isOpen hγ.torsion_eq 2 hs]
  ring

/-! ### 2. Lemma `\ref{Th-N3=0}`: vanishing of $N_3$ and constancy of $T_3, B_3$ -/

private lemma subsingleton_of_isPreconnected_finite {S : Set ℝ}
    (hconn : IsPreconnected S) (hfin : S.Finite) : S.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hclosed : IsClosed (S \ {x}) := hfin.sdiff.isClosed
  have hsub : S ⊆ ({x} : Set ℝ)ᶜ ∪ (S \ {x})ᶜ := by
    intro z hz
    by_cases hzx : z = x
    · right; simp [hzx]
    · left; exact hzx
  rcases hconn ({x} : Set ℝ)ᶜ (S \ {x})ᶜ isOpen_compl_singleton hclosed.isOpen_compl
    hsub ⟨y, hy, show y ∈ ({x} : Set ℝ)ᶜ from Ne.symm hne⟩ ⟨x, hx, by simp⟩ with
    ⟨z, hzS, hzne, hzn⟩
  exact hzn ⟨hzS, hzne⟩

/-- **Lemma `\ref{Th-N3=0}` (i)**: For any proper triharmonic Frenet helix in `Sol`, the vertical
component $N_3(s) = \langle N(s), E_3 \rangle$ vanishes identically along $\gamma$. -/
theorem IsSolFrenetHelixOn.frameCoord3_solPrincipalNormal_eq_zero {γ : ℝ → Sol} {U : Set ℝ}
    {a b : ℝ} (hγ : IsSolFrenetHelixOn γ U a b)
    (htri : IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U)
    {s : ℝ} (hs : s ∈ U) :
    frameCoord3 (γ s) (solPrincipalNormal γ U s) = 0 := by
  by_contra hN3
  have hU : U.Nonempty := ⟨s, hs⟩
  obtain ⟨_, hN, hB⟩ := (hγ.frenet.isProperTriharmonicCurveWithin_iff_frenet hU).1 htri s hs
  rw [hγ.triharmonicEqN_eq hs] at hN
  rw [hγ.triharmonicEqB_eq hs] at hB
  set T3 := frameCoord3 (γ s) (solUnitTangent γ U s)
  set N3 := frameCoord3 (γ s) (solPrincipalNormal γ U s)
  set B3 := frameCoord3 (γ s) (solBinormal γ U s)
  have ha : 0 < a := hγ.curvature_pos_const
  have hB_lin : 2 * a ^ 2 * B3 + b ^ 2 * B3 + a * b * T3 = 0 := by
    rcases mul_eq_zero.1 hB with h2a | hlin
    · exact absurd h2a (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hN3)
    · exact hlin
  have hN_fac :
      a ^ 4 - 2 * a * b * B3 * T3 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 ^ 2) = 0 := by
    rcases mul_eq_zero.1 hN with ha0 | hfac
    · exfalso; linarith
    · exact hfac
  have hzero : (2 * a ^ 2 + b ^ 2) * (a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2)) = 0 := by
    linear_combination (2 * a ^ 2 + b ^ 2) * hN_fac + 2 * (2 * a ^ 2 + b ^ 2) * B3 * hB_lin
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have ha4 : 0 < a ^ 4 := pow_pos ha 4
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have h2ab : 0 < 2 * a ^ 2 + b ^ 2 := by nlinarith
  have hpos_sum : 0 < a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2) := by
    nlinarith
  nlinarith

/-- **Lemma `\ref{Th-N3=0}` (ii)**: Along a proper triharmonic Frenet helix on a connected open
interval $U \subseteq \mathbb{R}$, both vertical frame coordinates $T_3$ and $B_3$ are constant. -/
theorem IsSolFrenetHelixOn.const_frameCoord3_of_isPreconnected {γ : ℝ → Sol} {U : Set ℝ}
    {a b : ℝ} (hγ : IsSolFrenetHelixOn γ U a b) (hconn : IsPreconnected U)
    (htri : IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U) :
    ∃ c₁ cB : ℝ, c₁ ^ 2 + cB ^ 2 = 1 ∧
      (∀ s ∈ U, frameCoord3 (γ s) (solUnitTangent γ U s) = c₁) ∧
      (∀ s ∈ U, frameCoord3 (γ s) (solBinormal γ U s) = cB) := by
  by_cases hU : U.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hU
    set T3 : ℝ → ℝ := fun s ↦ frameCoord3 (γ s) (solUnitTangent γ U s)
    set B3 : ℝ → ℝ := fun s ↦ frameCoord3 (γ s) (solBinormal γ U s)
    have hTB_sq : ∀ s ∈ U, T3 s ^ 2 + B3 s ^ 2 = 1 := fun s hs ↦ by
      have horth :=
        frameCoord3_sq_sum_of_orthonormal (γ s) (hγ.frenet.orthonormal_solFrenetFrame hs)
      have hN0 := hγ.frameCoord3_solPrincipalNormal_eq_zero htri hs
      dsimp only [T3, B3]
      linear_combination horth - (frameCoord3 (γ s) (solPrincipalNormal γ U s) + 0) * hN0
    let P : ℝ[X] :=
      C (4 * a ^ 2 * b ^ 2) * X ^ 2 * (X ^ 2 - 1) +
        (C (a ^ 4) + C (2 * a ^ 2 + b ^ 2) * (C (1 + b ^ 2) - C 2 * X ^ 2)) ^ 2
    have hP_ne : P ≠ 0 := by
      intro hP0
      have h0 := congr_arg (Polynomial.eval 0) hP0
      simp only [P, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_zero,
        zero_add, eval_zero] at h0
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos hγ.curvature_pos_const
      have ha4 : 0 < a ^ 4 := pow_pos hγ.curvature_pos_const 4
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      have hpos : 0 < a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2) := by nlinarith
      nlinarith
    have hPB : ∀ s ∈ U, P.eval (B3 s) = 0 := fun s hs ↦ by
      obtain ⟨_, hN, _⟩ :=
        (hγ.frenet.isProperTriharmonicCurveWithin_iff_frenet ⟨s, hs⟩).1 htri s hs
      rw [hγ.triharmonicEqN_eq hs] at hN
      have hN_fac :
          a ^ 4 - 2 * a * b * B3 s * T3 s +
            (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 s ^ 2) = 0 := by
        rcases mul_eq_zero.1 hN with ha0 | hfac
        · exfalso; linarith [hγ.curvature_pos_const]
        · exact hfac
      have hsq :
          4 * a ^ 2 * b ^ 2 * B3 s ^ 2 * (B3 s ^ 2 - 1) +
            (a ^ 4 + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 s ^ 2)) ^ 2 = 0 := by
        have hT2 := hTB_sq s hs
        linear_combination
          (a ^ 4 + 2 * a * b * B3 s * T3 s + (2 * a ^ 2 + b ^ 2) * (1 + b ^ 2 - 2 * B3 s ^ 2)) *
            hN_fac + 4 * a ^ 2 * b ^ 2 * B3 s ^ 2 * hT2
      simp only [P, eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one]
      exact hsq
    obtain ⟨_, _, _, _, hB1, hB2, hB3, _⟩ := hγ.frenet.contDiffOn_frenet_invariants
    have hB_cont : ContinuousOn B3 U := hB3.continuousOn
    have hB_fin : (B3 '' U).Finite :=
      (P.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot]
        exact hsy ▸ hPB s hs
    have hB_sub : (B3 '' U).Subsingleton :=
      subsingleton_of_isPreconnected_finite (hconn.image B3 hB_cont) hB_fin
    have hB_const : ∀ s ∈ U, B3 s = B3 s₀ := fun s hs ↦
      hB_sub ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
    let Q : ℝ[X] := X ^ 2 - C (T3 s₀ ^ 2)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have h2 := congr_arg (fun q : ℝ[X] ↦ q.coeff 2) hQ0
      simp only [Q, coeff_sub, coeff_X_pow, coeff_C, Nat.reduceEqDiff, ↓reduceIte, sub_zero,
        coeff_zero, one_ne_zero] at h2
    have hQT : ∀ s ∈ U, Q.eval (T3 s) = 0 := fun s hs ↦ by
      simp only [Q, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      have h1 := hTB_sq s hs
      have h2 := hTB_sq s₀ hs₀
      rw [hB_const s hs] at h1
      linarith
    obtain ⟨_, _, hz⟩ := hγ.frenet.contDiffOn_coords
    have hz1 : ContDiffOn ℝ ∞ (deriv (fun r ↦ (γ r).z)) U :=
      (hz.derivWithin hγ.frenet.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
        fun s hs ↦ (derivWithin_of_mem_nhds (hγ.frenet.isOpen.mem_nhds hs)).symm
    have hT_cont : ContinuousOn T3 U :=
      hz1.continuousOn.congr fun s hs ↦
        frameCoord3_solUnitTangent hγ.frenet.isOpen hγ.frenet.contMDiffOn hs
    have hT_fin : (T3 '' U).Finite :=
      (Q.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot]
        exact hsy ▸ hQT s hs
    have hT_sub : (T3 '' U).Subsingleton :=
      subsingleton_of_isPreconnected_finite (hconn.image T3 hT_cont) hT_fin
    have hT_const : ∀ s ∈ U, T3 s = T3 s₀ := fun s hs ↦
      hT_sub ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
    exact ⟨T3 s₀, B3 s₀, hTB_sq s₀ hs₀, hT_const, hB_const⟩
  · exact ⟨1, 0, by ring, fun s hs ↦ False.elim (hU ⟨s, hs⟩),
      fun s hs ↦ False.elim (hU ⟨s, hs⟩)⟩

/-! ### 3. Coordinate formulas `\ref{T3N3B3}` and exponential helix family -/

/-- Vertical component $N_3(s) = \frac{1}{\kappa(s)}(z''(s) - e^{2z(s)} x'(s)^2 +
e^{-2z(s)} y'(s)^2)$ (`\label{T3N3B3}` (ii)). -/
theorem IsSolFrenetCurveOn.frameCoord3_solPrincipalNormal_eq {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    frameCoord3 (γ s) (solPrincipalNormal γ U s) =
      (solGeodesicCurvature γ U s)⁻¹ *
        (deriv (deriv (fun r ↦ (γ r).z)) s -
          exp (2 * (γ s).z) * deriv (fun r ↦ (γ r).x) s ^ 2 +
          exp (-2 * (γ s).z) * deriv (fun r ↦ (γ r).y) s ^ 2) := by
  rw [solPrincipalNormal_def, frameCoord3_smul, hγ.solCovAccel_eq_frame hs]
  simp

/-- Vertical component $B_3(s) = \frac{1}{\kappa(s)}(-y'(s) x''(s) + x'(s)(y''(s) - 4 y'(s) z'(s)))$
(`\label{T3N3B3}` (iii)). -/
theorem IsSolFrenetCurveOn.frameCoord3_solBinormal_eq {γ : ℝ → Sol} {U : Set ℝ}
    (hγ : IsSolFrenetCurveOn γ U) {s : ℝ} (hs : s ∈ U) :
    let x' := deriv (fun r ↦ (γ r).x) s
    let y' := deriv (fun r ↦ (γ r).y) s
    let z' := deriv (fun r ↦ (γ r).z) s
    let x'' := deriv (deriv (fun r ↦ (γ r).x)) s
    let y'' := deriv (deriv (fun r ↦ (γ r).y)) s
    frameCoord3 (γ s) (solBinormal γ U s) =
      (solGeodesicCurvature γ U s)⁻¹ * (-y' * x'' + x' * (y'' - 4 * y' * z')) := by
  dsimp only
  rw [solBinormal_def, riemannianCross_sol_eq, solPrincipalNormal_def, frameCoord1_smul,
    frameCoord2_smul, frameCoord1_solUnitTangent hγ.isOpen hγ.contMDiffOn hs,
    frameCoord2_solUnitTangent hγ.isOpen hγ.contMDiffOn hs, hγ.solCovAccel_eq_frame hs]
  simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul, frameCoord2_smul,
    frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3, frameCoord2_e1,
    frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2, frameCoord3_e3,
    mul_one, mul_zero, add_zero, zero_add]
  have hexp : exp (γ s).z * exp (-(γ s).z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination
    (solGeodesicCurvature γ U s)⁻¹ *
      (deriv (fun r ↦ (γ r).x) s *
          (deriv (deriv (fun r ↦ (γ r).y)) s -
            2 * deriv (fun r ↦ (γ r).y) s * deriv (fun r ↦ (γ r).z) s) -
        deriv (fun r ↦ (γ r).y) s *
          (deriv (deriv (fun r ↦ (γ r).x)) s +
            2 * deriv (fun r ↦ (γ r).x) s * deriv (fun r ↦ (γ r).z) s)) * hexp

/-- The 4-sign, 4-parameter exponential helix family (`\label{x1}`–`\label{parametrizations-c2}`):
$$\gamma_{\sigma_x, \sigma_y}(s) = \left(
  -\sigma_x \frac{\sqrt{1 - c_1^2}}{c_1 \sqrt{2 c_2}} e^{-c_1 s} + c_x,\;
  \sigma_y \frac{\sqrt{(1 - c_1^2) c_2}}{c_1 \sqrt{2}} e^{c_1 s} + c_y,\;
  \frac{1}{2}\log c_2 + c_1 s\right).$$ -/
@[expose] def expHelix (σx σy c₁ c₂ cx cy s : ℝ) : Sol :=
  mk
    (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)) * exp (-c₁ * s) + cx)
    (σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2) * exp (c₁ * s) + cy)
    (1 / 2 * log c₂ + c₁ * s)

@[simp, grind =] theorem x_expHelix (σx σy c₁ c₂ cx cy s : ℝ) :
    (expHelix σx σy c₁ c₂ cx cy s).x =
      -σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)) * exp (-c₁ * s) + cx := by simp [expHelix]

@[simp, grind =] theorem y_expHelix (σx σy c₁ c₂ cx cy s : ℝ) :
    (expHelix σx σy c₁ c₂ cx cy s).y =
      σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2) * exp (c₁ * s) + cy := by simp [expHelix]

@[simp, grind =] theorem z_expHelix (σx σy c₁ c₂ cx cy s : ℝ) :
    (expHelix σx σy c₁ c₂ cx cy s).z = 1 / 2 * log c₂ + c₁ * s := by simp [expHelix]

private lemma contMDiff_expHelix (σx σy c₁ c₂ cx cy : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) solModelWithCorners ∞ (expHelix σx σy c₁ c₂ cx cy) := by
  have heq : expHelix σx σy c₁ c₂ cx cy =
      toProd.symm ∘ fun s : ℝ ↦
        (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)) * exp (-c₁ * s) + cx,
          σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2) * exp (c₁ * s) + cy,
          1 / 2 * log c₂ + c₁ * s) := funext fun s ↦ by ext <;> simp
  rw [heq]
  have hsmooth : ContDiff ℝ ∞ fun s : ℝ ↦
      (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)) * exp (-c₁ * s) + cx,
        σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2) * exp (c₁ * s) + cy,
        1 / 2 * log c₂ + c₁ * s) := by fun_prop
  have hsymm : ContMDiff solModelWithCorners solModelWithCorners ∞ toProd.symm := by
    simpa only [coe_toProdDiffeomorph_symm] using toProdDiffeomorph.symm.contMDiff (n := ∞)
  exact hsymm.comp hsmooth.contMDiff

private lemma deriv_x_expHelix (σx σy c₁ c₂ cx cy s : ℝ) (hc₁ : c₁ ≠ 0) :
    deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).x) s =
      σx * √(1 - c₁ ^ 2) / √(2 * c₂) * exp (-c₁ * s) := by
  have hd : HasDerivAt (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).x)
      ((-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂))) * (exp (-c₁ * s) * (-c₁))) s := by
    simpa only [x_expHelix, id_eq, mul_one] using
      (((hasDerivAt_id s).const_mul (-c₁)).exp.const_mul
        (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)))).add_const cx
  rw [hd.deriv]
  field_simp [hc₁]

private lemma deriv_y_expHelix (σx σy c₁ c₂ cx cy s : ℝ) (hc₁ : c₁ ≠ 0) :
    deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).y) s =
      σy * √((1 - c₁ ^ 2) * c₂) / √2 * exp (c₁ * s) := by
  have hd : HasDerivAt (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).y)
      ((σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2)) * (exp (c₁ * s) * c₁)) s := by
    simpa only [y_expHelix, id_eq, mul_one] using
      (((hasDerivAt_id s).const_mul c₁).exp.const_mul
        (σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2))).add_const cy
  rw [hd.deriv]
  field_simp [hc₁]

private lemma deriv_z_expHelix (σx σy c₁ c₂ cx cy s : ℝ) :
    deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).z) s = c₁ := by
  have hd : HasDerivAt (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).z) c₁ s := by
    simpa only [z_expHelix, id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul c₁).const_add (1 / 2 * log c₂)
  exact hd.deriv

private lemma deriv2_x_expHelix (σx σy c₁ c₂ cx cy s : ℝ) (hc₁ : c₁ ≠ 0) :
    deriv (deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).x)) s =
      -c₁ * (σx * √(1 - c₁ ^ 2) / √(2 * c₂) * exp (-c₁ * s)) := by
  have heq : deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).x) =
      fun r ↦ σx * √(1 - c₁ ^ 2) / √(2 * c₂) * exp (-c₁ * r) :=
    funext fun r ↦ deriv_x_expHelix σx σy c₁ c₂ cx cy r hc₁
  have hd : HasDerivAt (fun r ↦ σx * √(1 - c₁ ^ 2) / √(2 * c₂) * exp (-c₁ * r))
      ((σx * √(1 - c₁ ^ 2) / √(2 * c₂)) * (exp (-c₁ * s) * (-c₁))) s := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul (-c₁)).exp.const_mul (σx * √(1 - c₁ ^ 2) / √(2 * c₂))
  rw [heq, hd.deriv]
  ring

private lemma deriv2_y_expHelix (σx σy c₁ c₂ cx cy s : ℝ) (hc₁ : c₁ ≠ 0) :
    deriv (deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).y)) s =
      c₁ * (σy * √((1 - c₁ ^ 2) * c₂) / √2 * exp (c₁ * s)) := by
  have heq : deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).y) =
      fun r ↦ σy * √((1 - c₁ ^ 2) * c₂) / √2 * exp (c₁ * r) :=
    funext fun r ↦ deriv_y_expHelix σx σy c₁ c₂ cx cy r hc₁
  have hd : HasDerivAt (fun r ↦ σy * √((1 - c₁ ^ 2) * c₂) / √2 * exp (c₁ * r))
      ((σy * √((1 - c₁ ^ 2) * c₂) / √2) * (exp (c₁ * s) * c₁)) s := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul c₁).exp.const_mul (σy * √((1 - c₁ ^ 2) * c₂) / √2)
  rw [heq, hd.deriv]
  ring

private lemma deriv2_z_expHelix (σx σy c₁ c₂ cx cy s : ℝ) :
    deriv (deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).z)) s = 0 := by
  have heq : deriv (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).z) = fun _ ↦ c₁ :=
    funext fun r ↦ deriv_z_expHelix σx σy c₁ c₂ cx cy r
  rw [heq, deriv_const']

/-- Every member of the exponential family `expHelix` with $\sigma_x, \sigma_y \in \{-1, 1\}$,
$0 < |c_1| < 1$, and $c_2 > 0$ is a global Frenet helix in `Sol` with geodesic curvature
$a = |c_1| \sqrt{1 - c_1^2}$, torsion $b = \sigma_x \sigma_y (1 - c_1^2)$, and vertical
coordinates $T_3 = c_1$ and $B_3 = -(c_1 / |c_1|) \sigma_x \sigma_y \sqrt{1 - c_1^2}$. -/
theorem isSolFrenetHelix_expHelix {σx σy c₁ c₂ cx cy : ℝ}
    (hσx : σx ^ 2 = 1) (hσy : σy ^ 2 = 1) (hc₁0 : c₁ ≠ 0) (hc₁1 : c₁ ^ 2 < 1) (hc₂ : 0 < c₂) :
    IsSolFrenetHelix (expHelix σx σy c₁ c₂ cx cy)
      (|c₁| * √(1 - c₁ ^ 2)) (σx * σy * (1 - c₁ ^ 2)) ∧
    ∀ s : ℝ,
      frameCoord3 (expHelix σx σy c₁ c₂ cx cy s)
          (solUnitTangent (expHelix σx σy c₁ c₂ cx cy) Set.univ s) = c₁ ∧
      frameCoord3 (expHelix σx σy c₁ c₂ cx cy s)
          (solBinormal (expHelix σx σy c₁ c₂ cx cy) Set.univ s) =
        -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) := by
  set γ := expHelix σx σy c₁ c₂ cx cy
  have h1c : 0 < 1 - c₁ ^ 2 := sub_pos.2 hc₁1
  have hsq_1c : √(1 - c₁ ^ 2) ^ 2 = 1 - c₁ ^ 2 := sq_sqrt h1c.le
  have hsq_2c2 : √(2 * c₂) ^ 2 = 2 * c₂ := sq_sqrt (by linarith)
  have hsq_2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hsqrt_prod : √((1 - c₁ ^ 2) * c₂) = √(1 - c₁ ^ 2) * √c₂ := sqrt_mul h1c.le c₂
  have hsqrt_2c2 : √(2 * c₂) = √2 * √c₂ := sqrt_mul (by norm_num) c₂
  have hc2_ne : c₂ ≠ 0 := hc₂.ne'
  have hsc2_ne : √c₂ ≠ 0 := sqrt_ne_zero'.2 hc₂
  have hsq1c_ne : √(1 - c₁ ^ 2) ≠ 0 := sqrt_ne_zero'.2 h1c
  have hcd : ContMDiffOn 𝓘(ℝ, ℝ) solModelWithCorners ∞ γ Set.univ :=
    (contMDiff_expHelix σx σy c₁ c₂ cx cy).contMDiffOn
  have hexp_z : ∀ s : ℝ, exp (γ s).z = √c₂ * exp (c₁ * s) := fun s ↦ by
    rw [z_expHelix, exp_add, mul_comm ((1 : ℝ) / 2) (log c₂), exp_mul, exp_log hc₂]
    have hhalf : c₂ ^ ((1 : ℝ) / 2) = √c₂ := (sqrt_eq_rpow c₂).symm
    rw [hhalf]
  have hexp_nz : ∀ s : ℝ, exp (-(γ s).z) = (√c₂)⁻¹ * exp (-c₁ * s) := fun s ↦ by
    rw [exp_neg, hexp_z, mul_inv, ← exp_neg, neg_mul]
  have hT1 : ∀ s : ℝ,
      frameCoord1 (γ s) (solUnitTangent γ Set.univ s) = σx * √(1 - c₁ ^ 2) / √2 := fun s ↦ by
    rw [frameCoord1_solUnitTangent isOpen_univ hcd (mem_univ s),
      deriv_x_expHelix σx σy c₁ c₂ cx cy s hc₁0, hexp_z, hsqrt_2c2]
    have he : exp (-c₁ * s) * exp (c₁ * s) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    calc σx * √(1 - c₁ ^ 2) / (√2 * √c₂) * exp (-c₁ * s) * (√c₂ * exp (c₁ * s))
        = (σx * √(1 - c₁ ^ 2) / √2) * (√c₂ / √c₂) * (exp (-c₁ * s) * exp (c₁ * s)) := by ring
      _ = σx * √(1 - c₁ ^ 2) / √2 := by rw [div_self hsc2_ne, he]; ring
  have hT2 : ∀ s : ℝ,
      frameCoord2 (γ s) (solUnitTangent γ Set.univ s) = σy * √(1 - c₁ ^ 2) / √2 := fun s ↦ by
    rw [frameCoord2_solUnitTangent isOpen_univ hcd (mem_univ s),
      deriv_y_expHelix σx σy c₁ c₂ cx cy s hc₁0, hexp_nz, hsqrt_prod]
    have he : exp (c₁ * s) * exp (-c₁ * s) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
    calc σy * (√(1 - c₁ ^ 2) * √c₂) / √2 * exp (c₁ * s) * ((√c₂)⁻¹ * exp (-c₁ * s))
        = (σy * √(1 - c₁ ^ 2) / √2) * (√c₂ * (√c₂)⁻¹) * (exp (c₁ * s) * exp (-c₁ * s)) := by ring
      _ = σy * √(1 - c₁ ^ 2) / √2 := by rw [mul_inv_cancel₀ hsc2_ne, he]; ring
  have hT3 : ∀ s : ℝ,
      frameCoord3 (γ s) (solUnitTangent γ Set.univ s) = c₁ := fun s ↦ by
    rw [frameCoord3_solUnitTangent isOpen_univ hcd (mem_univ s),
      deriv_z_expHelix σx σy c₁ c₂ cx cy s]
  have hunit : ∀ s ∈ Set.univ, ‖solUnitTangent γ Set.univ s‖ = 1 := fun s _ ↦ by
    have hsq : ‖solUnitTangent γ Set.univ s‖ ^ 2 = 1 := by
      rw [norm_sq_eq_frameCoord_sq, hT1 s, hT2 s, hT3 s, div_pow, div_pow, mul_pow, mul_pow,
        hσx, hσy, hsq_1c, hsq_2]
      ring
    nlinarith [norm_nonneg (solUnitTangent γ Set.univ s)]
  have hpos_a : 0 < |c₁| * √(1 - c₁ ^ 2) := mul_pos (abs_pos.2 hc₁0) (sqrt_pos.2 h1c)
  have hcov_eq : ∀ s : ℝ, solCovAccel γ Set.univ s =
      (c₁ * (σx * √(1 - c₁ ^ 2) / √2)) • e1 (γ s) +
        (-c₁ * (σy * √(1 - c₁ ^ 2) / √2)) • e2 (γ s) +
        (0 : ℝ) • e3 (γ s) := fun s ↦ by
    have hT1_ev : EqOn (fun r ↦ frameCoord1 (γ r) (curveVelocity solModelWithCorners γ r))
        (fun _ ↦ σx * √(1 - c₁ ^ 2) / √2) Set.univ := by
      intro r _; dsimp only
      rw [← curveVelocityWithin_univ, ← solUnitTangent_def]
      exact hT1 r
    have hT2_ev : EqOn (fun r ↦ frameCoord2 (γ r) (curveVelocity solModelWithCorners γ r))
        (fun _ ↦ σy * √(1 - c₁ ^ 2) / √2) Set.univ := by
      intro r _; dsimp only
      rw [← curveVelocityWithin_univ, ← solUnitTangent_def]
      exact hT2 r
    have hT3_ev : EqOn (fun r ↦ frameCoord3 (γ r) (curveVelocity solModelWithCorners γ r))
        (fun _ ↦ c₁) Set.univ := by
      intro r _; dsimp only
      rw [← curveVelocityWithin_univ, ← solUnitTangent_def]
      exact hT3 r
    have hf1 : HasDerivAt (fun r ↦ frameCoord1 (γ r) (curveVelocity solModelWithCorners γ r))
        0 s := (hasDerivAt_const s (σx * √(1 - c₁ ^ 2) / √2)).congr_of_eventuallyEq
          (Filter.eventually_of_mem univ_mem hT1_ev)
    have hf2 : HasDerivAt (fun r ↦ frameCoord2 (γ r) (curveVelocity solModelWithCorners γ r))
        0 s := (hasDerivAt_const s (σy * √(1 - c₁ ^ 2) / √2)).congr_of_eventuallyEq
          (Filter.eventually_of_mem univ_mem hT2_ev)
    have hf3 : HasDerivAt (fun r ↦ frameCoord3 (γ r) (curveVelocity solModelWithCorners γ r))
        0 s := (hasDerivAt_const s c₁).congr_of_eventuallyEq
          (Filter.eventually_of_mem univ_mem hT3_ev)
    rw [solCovAccel_eq_alongCurve isOpen_univ (mem_univ s),
      alongCurve_sol_eq
        ((hcd.mdifferentiableOn (by simp) s (mem_univ s)).mdifferentiableAt univ_mem)
        hf1.differentiableAt hf2.differentiableAt hf3.differentiableAt,
      hf1.deriv, hf2.deriv, hf3.deriv]
    have hT1_s := hT1_ev (mem_univ s); dsimp only at hT1_s
    have hT2_s := hT2_ev (mem_univ s); dsimp only at hT2_s
    have hT3_s := hT3_ev (mem_univ s); dsimp only at hT3_s
    dsimp only
    rw [hT1_s, hT2_s, hT3_s]
    apply ext_frameCoord
    · simp; ring
    · simp; ring
    · simp; ring_nf; rw [hσx, hσy]; ring
  have hκ_eq : ∀ s : ℝ, solGeodesicCurvature γ Set.univ s = |c₁| * √(1 - c₁ ^ 2) := fun s ↦ by
    have hsq : ‖solCovAccel γ Set.univ s‖ ^ 2 = (|c₁| * √(1 - c₁ ^ 2)) ^ 2 := by
      rw [hcov_eq s, norm_sq_eq_frameCoord_sq]
      simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
        frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
        frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
        frameCoord3_e3, mul_one, mul_zero, add_zero, zero_add]
      rw [mul_pow, div_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hσx, hσy, hsq_1c, hsq_2,
        sq_abs]
      ring
    rw [solGeodesicCurvature_def]
    nlinarith [norm_nonneg (solCovAccel γ Set.univ s)]
  have hfrenet : IsSolFrenetCurveOn γ Set.univ :=
    ⟨isOpen_univ, hcd, hunit, fun s _ ↦ by rw [hκ_eq s]; exact hpos_a⟩
  have hN1 : ∀ s : ℝ, frameCoord1 (γ s) (solPrincipalNormal γ Set.univ s) =
      (c₁ / |c₁|) * (σx / √2) := fun s ↦ by
    rw [solPrincipalNormal_def, frameCoord1_smul, hκ_eq s, hcov_eq s]
    simp only [frameCoord1_add, frameCoord1_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      mul_one, mul_zero, add_zero]
    calc (|c₁| * √(1 - c₁ ^ 2))⁻¹ * (c₁ * (σx * √(1 - c₁ ^ 2) / √2))
        = (c₁ / |c₁|) * (σx / √2) * (√(1 - c₁ ^ 2) / √(1 - c₁ ^ 2)) := by ring
      _ = (c₁ / |c₁|) * (σx / √2) := by rw [div_self hsq1c_ne, mul_one]
  have hN2 : ∀ s : ℝ, frameCoord2 (γ s) (solPrincipalNormal γ Set.univ s) =
      -(c₁ / |c₁|) * (σy / √2) := fun s ↦ by
    rw [solPrincipalNormal_def, frameCoord2_smul, hκ_eq s, hcov_eq s]
    simp only [frameCoord2_add, frameCoord2_smul, frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
      mul_one, mul_zero, add_zero, zero_add]
    calc (|c₁| * √(1 - c₁ ^ 2))⁻¹ * (-c₁ * (σy * √(1 - c₁ ^ 2) / √2))
        = -(c₁ / |c₁|) * (σy / √2) * (√(1 - c₁ ^ 2) / √(1 - c₁ ^ 2)) := by ring
      _ = -(c₁ / |c₁|) * (σy / √2) := by rw [div_self hsq1c_ne, mul_one]
  have hN3 : ∀ s : ℝ, frameCoord3 (γ s) (solPrincipalNormal γ Set.univ s) = 0 := fun s ↦ by
    rw [solPrincipalNormal_def, frameCoord3_smul, hcov_eq s]
    simp
  have hB1 : ∀ s : ℝ, frameCoord1 (γ s) (solBinormal γ Set.univ s) =
      (c₁ / |c₁|) * (σy * c₁ / √2) := fun s ↦ by
    rw [solBinormal_def, riemannianCross_sol_eq]
    simp only [frameCoord1_add, frameCoord1_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      hT2 s, hT3 s, hN2 s, hN3 s, mul_one, mul_zero, add_zero]
    ring
  have hB2 : ∀ s : ℝ, frameCoord2 (γ s) (solBinormal γ Set.univ s) =
      (c₁ / |c₁|) * (σx * c₁ / √2) := fun s ↦ by
    rw [solBinormal_def, riemannianCross_sol_eq]
    simp only [frameCoord2_add, frameCoord2_smul, frameCoord2_e1, frameCoord2_e2, frameCoord2_e3,
      hT1 s, hT3 s, hN1 s, hN3 s, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hB3 : ∀ s : ℝ, frameCoord3 (γ s) (solBinormal γ Set.univ s) =
      -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) := fun s ↦ by
    rw [solBinormal_def, riemannianCross_sol_eq]
    simp only [frameCoord3_add, frameCoord3_smul, frameCoord3_e1, frameCoord3_e2, frameCoord3_e3,
      hT1 s, hT2 s, hN1 s, hN2 s, mul_one, mul_zero, add_zero, zero_add]
    have hsq_prod : √(1 - c₁ ^ 2) * √(1 - c₁ ^ 2) = 1 - c₁ ^ 2 := by rw [← sq, hsq_1c]
    have hsq2_prod : √2 * √2 = 2 := by rw [← sq, hsq_2]
    calc σx * √(1 - c₁ ^ 2) / √2 * (-(c₁ / |c₁|) * (σy / √2)) -
          σy * √(1 - c₁ ^ 2) / √2 * ((c₁ / |c₁|) * (σx / √2))
        = -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) * (2 / (√2 * √2)) := by ring
      _ = -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) := by
          rw [hsq2_prod, div_self (by norm_num), mul_one]
  have hτ_eq : ∀ s : ℝ, solTorsion γ Set.univ s = σx * σy * (1 - c₁ ^ 2) := fun s ↦ by
    have hfB1 : HasDerivAt (fun r ↦ frameCoord1 (γ r) (solBinormal γ Set.univ r)) 0 s :=
      (hasDerivAt_const s ((c₁ / |c₁|) * (σy * c₁ / √2))).congr_of_eventuallyEq
        (Filter.eventually_of_mem univ_mem fun r _ ↦ hB1 r)
    have hfB2 : HasDerivAt (fun r ↦ frameCoord2 (γ r) (solBinormal γ Set.univ r)) 0 s :=
      (hasDerivAt_const s ((c₁ / |c₁|) * (σx * c₁ / √2))).congr_of_eventuallyEq
        (Filter.eventually_of_mem univ_mem fun r _ ↦ hB2 r)
    have hfB3 : HasDerivAt (fun r ↦ frameCoord3 (γ r) (solBinormal γ Set.univ r)) 0 s :=
      (hasDerivAt_const s (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2))).congr_of_eventuallyEq
        (Filter.eventually_of_mem univ_mem fun r _ ↦ hB3 r)
    have hcovB : alongCurveWithin solLeviCivita γ (solBinormal γ Set.univ) Set.univ s =
        (0 + (σx * √(1 - c₁ ^ 2) / √2) * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2))) • e1 (γ s) +
        (0 - (σy * √(1 - c₁ ^ 2) / √2) * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2))) • e2 (γ s) +
        (0 - (σx * √(1 - c₁ ^ 2) / √2) * ((c₁ / |c₁|) * (σy * c₁ / √2)) +
          (σy * √(1 - c₁ ^ 2) / √2) * ((c₁ / |c₁|) * (σx * c₁ / √2))) • e3 (γ s) := by
      rw [alongCurveWithin_sol_eq_of_isOpen isOpen_univ (mem_univ s)
        ((hcd s (mem_univ s)).mdifferentiableWithinAt (by simp))
        hfB1.differentiableAt.differentiableWithinAt hfB2.differentiableAt.differentiableWithinAt
        hfB3.differentiableAt.differentiableWithinAt]
      simp only [derivWithin_of_isOpen isOpen_univ (mem_univ s), hfB1.deriv, hfB2.deriv,
        hfB3.deriv, ← solUnitTangent_def, hT1 s, hT2 s, hB1 s, hB2 s, hB3 s]
    rw [solTorsion_def, hcovB, inner_eq_frameCoord]
    simp only [frameCoord1_add, frameCoord2_add, frameCoord3_add, frameCoord1_smul,
      frameCoord2_smul, frameCoord3_smul, frameCoord1_e1, frameCoord1_e2, frameCoord1_e3,
      frameCoord2_e1, frameCoord2_e2, frameCoord2_e3, frameCoord3_e1, frameCoord3_e2,
      frameCoord3_e3, hN1 s, hN2 s, hN3 s, mul_one, mul_zero, add_zero, zero_add]
    have hsign_c1 : (c₁ / |c₁|) ^ 2 = 1 := by
      rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hc₁0).ne']
    have hsq_prod : √(1 - c₁ ^ 2) * √(1 - c₁ ^ 2) = 1 - c₁ ^ 2 := by rw [← sq, hsq_1c]
    have hsq2_prod : √2 * √2 = 2 := by rw [← sq, hsq_2]
    calc -(σx * √(1 - c₁ ^ 2) / √2 * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) *
            ((c₁ / |c₁|) * (σx / √2)) +
          (0 - σy * √(1 - c₁ ^ 2) / √2 * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2))) *
            (-(c₁ / |c₁|) * (σy / √2)))
        = (c₁ / |c₁|) ^ 2 * (σx ^ 2 + σy ^ 2) * σx * σy * (√(1 - c₁ ^ 2) * √(1 - c₁ ^ 2)) /
            (√2 * √2) := by ring
      _ = 1 * (1 + 1) * σx * σy * (1 - c₁ ^ 2) / 2 := by
          rw [hsign_c1, hσx, hσy, hsq_prod, hsq2_prod]
      _ = σx * σy * (1 - c₁ ^ 2) := by ring
  exact ⟨⟨hfrenet, hpos_a, fun s _ ↦ hκ_eq s, fun s _ ↦ hτ_eq s⟩, fun s ↦ ⟨hT3 s, hB3 s⟩⟩

/-- Along any member of `expHelix`, the principal-normal tritension component `triharmonicEqN`
equals $2 a c_1^2 (1 - c_1^2) > 0$, independent of $\sigma_x, \sigma_y \in \{-1, 1\}$. -/
theorem triharmonicEqN_expHelix_pos {σx σy c₁ c₂ cx cy : ℝ}
    (hσx : σx ^ 2 = 1) (hσy : σy ^ 2 = 1) (hc₁0 : c₁ ≠ 0) (hc₁1 : c₁ ^ 2 < 1) (hc₂ : 0 < c₂)
    (s : ℝ) :
    0 < triharmonicEqN (expHelix σx σy c₁ c₂ cx cy) Set.univ s := by
  obtain ⟨hhel, hTB⟩ := isSolFrenetHelix_expHelix hσx hσy hc₁0 hc₁1 hc₂
  rw [hhel.triharmonicEqN_eq (mem_univ s), (hTB s).1, (hTB s).2]
  have h1c : 0 < 1 - c₁ ^ 2 := sub_pos.2 hc₁1
  have hsq_1c : √(1 - c₁ ^ 2) ^ 2 = 1 - c₁ ^ 2 := sq_sqrt h1c.le
  have hsign_c1 : (c₁ / |c₁|) * c₁ = |c₁| := by
    rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_left₀ _ (abs_ne_zero.2 hc₁0)]
  have hval :
      (|c₁| * √(1 - c₁ ^ 2)) *
        ((|c₁| * √(1 - c₁ ^ 2)) ^ 4 -
          2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
            (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ +
          (2 * (|c₁| * √(1 - c₁ ^ 2)) ^ 2 + (σx * σy * (1 - c₁ ^ 2)) ^ 2) *
            (1 + (σx * σy * (1 - c₁ ^ 2)) ^ 2 -
              2 * (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2)) =
      2 * (|c₁| * √(1 - c₁ ^ 2)) * c₁ ^ 2 * (1 - c₁ ^ 2) := by
    have hsign2 : (c₁ / |c₁|) ^ 2 = 1 := by
      rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hc₁0).ne']
    have hB3_sq : (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2 = 1 - c₁ ^ 2 := by
      calc (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) ^ 2
          = (c₁ / |c₁|) ^ 2 * σx ^ 2 * σy ^ 2 * √(1 - c₁ ^ 2) ^ 2 := by ring
        _ = 1 - c₁ ^ 2 := by rw [hsign2, hσx, hσy, hsq_1c]; ring
    have ha_sq : (|c₁| * √(1 - c₁ ^ 2)) ^ 2 = c₁ ^ 2 * (1 - c₁ ^ 2) := by
      rw [mul_pow, sq_abs, hsq_1c]
    have hb_sq : (σx * σy * (1 - c₁ ^ 2)) ^ 2 = (1 - c₁ ^ 2) ^ 2 := by
      calc (σx * σy * (1 - c₁ ^ 2)) ^ 2 = σx ^ 2 * σy ^ 2 * (1 - c₁ ^ 2) ^ 2 := by ring
        _ = (1 - c₁ ^ 2) ^ 2 := by rw [hσx, hσy]; ring
    have hB3T3 :
        2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
          (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁ =
          2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
            (-σx * σy * (|c₁| * √(1 - c₁ ^ 2))) := by
      calc 2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
            (-(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2)) * c₁
          = 2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
              (-σx * σy * (((c₁ / |c₁|) * c₁) * √(1 - c₁ ^ 2))) := by ring
        _ = 2 * (|c₁| * √(1 - c₁ ^ 2)) * (σx * σy * (1 - c₁ ^ 2)) *
              (-σx * σy * (|c₁| * √(1 - c₁ ^ 2))) := by rw [hsign_c1]
    have ha4 : (|c₁| * √(1 - c₁ ^ 2)) ^ 4 = c₁ ^ 4 * (1 - c₁ ^ 2) ^ 2 := by
      calc (|c₁| * √(1 - c₁ ^ 2)) ^ 4 = ((|c₁| * √(1 - c₁ ^ 2)) ^ 2) ^ 2 := by ring
        _ = c₁ ^ 4 * (1 - c₁ ^ 2) ^ 2 := by rw [ha_sq]; ring
    have ha3 : |c₁| ^ 3 = |c₁| * c₁ ^ 2 := by rw [pow_succ, sq_abs]; ring
    have hs3 : √(1 - c₁ ^ 2) ^ 3 = √(1 - c₁ ^ 2) * (1 - c₁ ^ 2) := by
      rw [pow_succ, hsq_1c]; ring
    rw [hB3_sq, hB3T3, ha4, hb_sq]
    ring_nf
    rw [ha3, hs3, hσx, hσy]
    ring
  rw [hval]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hhel.curvature_pos_const) (sq_pos_of_ne_zero hc₁0))
    h1c

/-! ### 4. ODE integration (`\label{z1}`–`\label{parametrizations-c2}`) and classification -/

private lemma eq_const_of_deriv_eq_zero_on_open_preconnected {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ s ∈ U, deriv f s = 0) {s₀ : ℝ} (hs₀ : s₀ ∈ U) :
    ∀ s ∈ U, f s = f s₀ := by
  have hloc : IsLocallyConstant (U.domRestrict f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨s, hs⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s hs
    have hconst_ball : ∀ x ∈ Metric.ball s ε, f x = f s := by
      intro x hx
      by_cases hxs : x = s
      · subst hxs; rfl
      · have hseg : Icc (min s x) (max s x) ⊆ U := by
          intro y hy
          apply hball
          rw [Metric.mem_ball, Real.dist_eq] at hx ⊢
          rw [abs_lt] at hx ⊢
          have hmin : min s x ≤ y := hy.1
          have hmax : y ≤ max s x := hy.2
          rcases le_total s x with hsx | hxs'
          · rw [min_eq_left hsx] at hmin; rw [max_eq_right hsx] at hmax; constructor <;> linarith
          · rw [min_eq_right hxs'] at hmin; rw [max_eq_left hxs'] at hmax; constructor <;> linarith
        have hcont : ContinuousOn f (Icc (min s x) (max s x)) := hf.continuousOn.mono hseg
        have hdiff_on : ∀ y ∈ Ioo (min s x) (max s x), DifferentiableAt ℝ f y := fun y hy ↦
          (hf.differentiableOn (by simp) y (hseg (Ioo_subset_Icc_self hy))).differentiableAt
            (hU.mem_nhds (hseg (Ioo_subset_Icc_self hy)))
        have hlt : min s x < max s x := min_lt_max.2 (Ne.symm hxs)
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont
          (fun y hy ↦ (hdiff_on y hy).differentiableWithinAt)
        have hcU : c ∈ U := hseg (Ioo_subset_Icc_self hc)
        rw [hd c hcU, eq_comm, div_eq_zero_iff] at hslope
        rcases hslope with hnum | hden
        · have hsub : f (max s x) = f (min s x) := sub_eq_zero.1 hnum
          rcases le_total s x with hsx | hxs'
          · simpa only [max_eq_right hsx, min_eq_left hsx] using hsub
          · simpa only [max_eq_left hxs', min_eq_right hxs'] using hsub.symm
        · exfalso; linarith
    have hnhds : Metric.ball s ε ∈ 𝓝 s := Metric.ball_mem_nhds s hε
    have hpre : Subtype.val ⁻¹' Metric.ball s ε ∈ 𝓝 (⟨s, hs⟩ : U) :=
      continuous_subtype_val.continuousAt hnhds
    exact Filter.eventually_of_mem hpre fun ⟨x, hxU⟩ hx ↦ hconst_ball x hx
  have : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  intro s hs
  exact hloc.apply_eq_of_isPreconnected (isPreconnected_univ : IsPreconnected (Set.univ : Set U))
    (mem_univ ⟨s, hs⟩) (mem_univ ⟨s₀, hs₀⟩)

/-- **ODE Integration (`\label{z1}`–`\label{parametrizations-c2}`)**: Any Frenet helix $\gamma$ on a
nonempty connected open set $U \subseteq \mathbb{R}$ with $N_3 \equiv 0$ and constant $T_3 = c_1$
coincides on $U$ with `expHelix σx σy c₁ c₂ cx cy` for some $\sigma_x, \sigma_y \in \{-1, 1\}$,
$0 < |c_1| < 1$, $c_2 > 0$, and $c_x, c_y \in \mathbb{R}$. -/
theorem IsSolFrenetHelixOn.eqOn_expHelix_of_frameCoord3_eq {γ : ℝ → Sol} {U : Set ℝ} {a b c₁ : ℝ}
    (hγ : IsSolFrenetHelixOn γ U a b) (hconn : IsPreconnected U) (hU : U.Nonempty)
    (hN3 : ∀ s ∈ U, frameCoord3 (γ s) (solPrincipalNormal γ U s) = 0)
    (hT3 : ∀ s ∈ U, frameCoord3 (γ s) (solUnitTangent γ U s) = c₁) :
    ∃ σx σy c₂ cx cy : ℝ, σx ^ 2 = 1 ∧ σy ^ 2 = 1 ∧ c₁ ≠ 0 ∧ c₁ ^ 2 < 1 ∧ 0 < c₂ ∧
      EqOn γ (expHelix σx σy c₁ c₂ cx cy) U := by
  obtain ⟨s₀, hs₀⟩ := hU
  obtain ⟨hx, hy, hz⟩ := hγ.frenet.contDiffOn_coords
  have hx1 : ContDiffOn ℝ ∞ (deriv fun s ↦ (γ s).x) U :=
    (hx.derivWithin hγ.frenet.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
      (fun s hs ↦ (derivWithin_of_isOpen hγ.frenet.isOpen hs).symm)
  have hy1 : ContDiffOn ℝ ∞ (deriv fun s ↦ (γ s).y) U :=
    (hy.derivWithin hγ.frenet.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
      (fun s hs ↦ (derivWithin_of_isOpen hγ.frenet.isOpen hs).symm)
  have hz1 : ContDiffOn ℝ ∞ (deriv fun s ↦ (γ s).z) U :=
    (hz.derivWithin hγ.frenet.isOpen.uniqueDiffOn (m := ∞) (by simp)).congr
      (fun s hs ↦ (derivWithin_of_isOpen hγ.frenet.isOpen hs).symm)
  have hz'_eq : ∀ s ∈ U, deriv (fun r ↦ (γ r).z) s = c₁ := fun s hs ↦ by
    rw [← frameCoord3_solUnitTangent hγ.frenet.isOpen hγ.frenet.contMDiffOn hs]
    exact hT3 s hs
  have hz''_eq : ∀ s ∈ U, deriv (deriv (fun r ↦ (γ r).z)) s = 0 := fun s hs ↦
    deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hz'_eq hs
  have hz_lin : ∀ s ∈ U, (γ s).z = ((γ s₀).z - c₁ * s₀) + c₁ * s := fun s hs ↦ by
    have hdiff_cd : ContDiffOn ℝ ∞ (fun r ↦ (γ r).z - c₁ * r) U :=
      hz.sub (contDiffOn_const.mul contDiffOn_id)
    have hder : ∀ r ∈ U, deriv (fun q ↦ (γ q).z - c₁ * q) r = 0 := fun r hr ↦ by
      have hd1 := ((hz.differentiableOn (by simp) r hr).differentiableAt
        (hγ.frenet.isOpen.mem_nhds hr)).hasDerivAt
      have hd2 : HasDerivAt (fun q : ℝ ↦ c₁ * q) c₁ r := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul c₁
      have hd_sub : HasDerivAt (fun q ↦ (γ q).z - c₁ * q)
          (deriv (fun s ↦ (γ s).z) r - c₁) r := hd1.sub hd2
      rw [hd_sub.deriv, hz'_eq r hr, sub_self]
    have hc := eq_const_of_deriv_eq_zero_on_open_preconnected hγ.frenet.isOpen hconn hdiff_cd hder
      hs₀ s hs
    linarith
  set z₀ := (γ s₀).z - c₁ * s₀
  set c₂ := exp (2 * z₀)
  have hc₂ : 0 < c₂ := exp_pos _
  have hlog_c2 : 1 / 2 * log c₂ = z₀ := by
    dsimp only [c₂]
    rw [log_exp]
    ring
  have hz_eq : ∀ s ∈ U, (γ s).z = 1 / 2 * log c₂ + c₁ * s := fun s hs ↦ by
    rw [hlog_c2]; exact hz_lin s hs
  have hxy_sq : ∀ s ∈ U,
      (exp (γ s).z * deriv (fun r ↦ (γ r).x) s) ^ 2 = (1 - c₁ ^ 2) / 2 ∧
      (exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) ^ 2 = (1 - c₁ ^ 2) / 2 := fun s hs ↦ by
    have hu := hγ.frenet.unitSpeed_coords hs
    have hn := hN3 s hs
    rw [hγ.frenet.frameCoord3_solPrincipalNormal_eq hs, hγ.curvature_eq s hs, hz''_eq s hs] at hn
    have ha_ne : a ≠ 0 := hγ.curvature_pos_const.ne'
    have hdiff_xy : 0 - exp (2 * (γ s).z) * deriv (fun r ↦ (γ r).x) s ^ 2 +
        exp (-2 * (γ s).z) * deriv (fun r ↦ (γ r).y) s ^ 2 = 0 := by
      rcases mul_eq_zero.1 hn with hainv | h0
      · exfalso; exact inv_ne_zero ha_ne hainv
      · exact h0
    have he1 : (exp (γ s).z * deriv (fun r ↦ (γ r).x) s) ^ 2 =
        exp (2 * (γ s).z) * deriv (fun r ↦ (γ r).x) s ^ 2 := by
      rw [mul_pow, sq, ← exp_add]; congr 2; ring
    have he2 : (exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) ^ 2 =
        exp (-2 * (γ s).z) * deriv (fun r ↦ (γ r).y) s ^ 2 := by
      rw [mul_pow, sq, ← exp_add]; congr 2; ring
    rw [hz'_eq s hs] at hu
    rw [he1, he2]
    constructor <;> linarith
  have hc₁1 : c₁ ^ 2 < 1 := by
    by_contra hge
    push Not at hge
    have h0 := (hxy_sq s₀ hs₀).1
    have hnonneg : 0 ≤ (exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀) ^ 2 := sq_nonneg _
    have hle : (1 - c₁ ^ 2) / 2 ≤ 0 := by linarith
    have heq0 : (1 - c₁ ^ 2) / 2 = 0 := le_antisymm hle (h0 ▸ hnonneg)
    have hc1_sq : c₁ ^ 2 = 1 := by linarith
    have hx0 : ∀ s ∈ U, deriv (fun r ↦ (γ r).x) s = 0 := fun s hs ↦ by
      have h1 := (hxy_sq s hs).1
      rw [hc1_sq, sub_self, zero_div, sq_eq_zero_iff, mul_eq_zero] at h1
      exact h1.resolve_left (exp_ne_zero _)
    have hy0 : ∀ s ∈ U, deriv (fun r ↦ (γ r).y) s = 0 := fun s hs ↦ by
      have h2 := (hxy_sq s hs).2
      rw [hc1_sq, sub_self, zero_div, sq_eq_zero_iff, mul_eq_zero] at h2
      exact h2.resolve_left (exp_ne_zero _)
    have hx''0 := deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hx0 hs₀
    have hy''0 := deriv_eq_zero_of_constOn_open hγ.frenet.isOpen hy0 hs₀
    have hκ0 := hγ.frenet.solGeodesicCurvature_sq_eq hs₀
    rw [hγ.curvature_eq s₀ hs₀, hx0 s₀ hs₀, hy0 s₀ hs₀, hz'_eq s₀ hs₀, hx''0, hy''0,
      hz''_eq s₀ hs₀] at hκ0
    simp only [mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at hκ0
    nlinarith [hγ.curvature_pos_const]
  have hc₁0 : c₁ ≠ 0 := by
    intro hc0
    have hf1 : ContDiffOn ℝ ∞ (fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s) U :=
      hz.exp.mul hx1
    have hf2 : ContDiffOn ℝ ∞ (fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) U :=
      hz.neg.exp.mul hy1
    let P1 : ℝ[X] := X ^ 2 - C ((1 - c₁ ^ 2) / 2)
    have hP1 : P1 ≠ 0 := fun h0 ↦ by
      have h2 := congr_arg (fun q : ℝ[X] ↦ q.coeff 2) h0
      simp [P1] at h2
    have hfin1 : ((fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s) '' U).Finite :=
      (P1.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1, IsRoot, ← hsy]
        simp only [P1, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
        exact (hxy_sq s hs).1
    have hsub1 := subsingleton_of_isPreconnected_finite (hconn.image _ hf1.continuousOn) hfin1
    have hfin2 : ((fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) '' U).Finite :=
      (P1.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1, IsRoot, ← hsy]
        simp only [P1, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
        exact (hxy_sq s hs).2
    have hsub2 := subsingleton_of_isPreconnected_finite (hconn.image _ hf2.continuousOn) hfin2
    have hd1 : deriv (fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s) s₀ = 0 :=
      deriv_eq_zero_of_constOn_open hγ.frenet.isOpen
        (fun s hs ↦ hsub1 ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩) hs₀
    have hd2 : deriv (fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) s₀ = 0 :=
      deriv_eq_zero_of_constOn_open hγ.frenet.isOpen
        (fun s hs ↦ hsub2 ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩) hs₀
    have hprod1 : deriv (fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s) s₀ =
        exp (γ s₀).z * (deriv (deriv (fun r ↦ (γ r).x)) s₀ +
          deriv (fun r ↦ (γ r).x) s₀ * deriv (fun r ↦ (γ r).z) s₀) := by
      have hdx := ((hx1.differentiableOn (by simp) s₀ hs₀).differentiableAt
        (hγ.frenet.isOpen.mem_nhds hs₀)).hasDerivAt
      have hze := ((hz.differentiableOn (by simp) s₀ hs₀).differentiableAt
        (hγ.frenet.isOpen.mem_nhds hs₀)).hasDerivAt
      have hmul1 : HasDerivAt (fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s)
          (exp (γ s₀).z * deriv (fun s ↦ (γ s).z) s₀ * deriv (fun s ↦ (γ s).x) s₀ +
            exp (γ s₀).z * deriv (deriv (fun s ↦ (γ s).x)) s₀) s₀ := hze.exp.mul hdx
      rw [hmul1.deriv]; ring
    have hprod2 : deriv (fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) s₀ =
        exp (-(γ s₀).z) * (deriv (deriv (fun r ↦ (γ r).y)) s₀ -
          deriv (fun r ↦ (γ r).y) s₀ * deriv (fun r ↦ (γ r).z) s₀) := by
      have hdy := ((hy1.differentiableOn (by simp) s₀ hs₀).differentiableAt
        (hγ.frenet.isOpen.mem_nhds hs₀)).hasDerivAt
      have hze := ((hz.differentiableOn (by simp) s₀ hs₀).differentiableAt
        (hγ.frenet.isOpen.mem_nhds hs₀)).hasDerivAt
      have hmul2 : HasDerivAt (fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s)
          (exp (-(γ s₀).z) * -deriv (fun s ↦ (γ s).z) s₀ * deriv (fun s ↦ (γ s).y) s₀ +
            exp (-(γ s₀).z) * deriv (deriv (fun s ↦ (γ s).y)) s₀) s₀ := hze.neg.exp.mul hdy
      rw [hmul2.deriv]; ring
    rw [hprod1, hz'_eq s₀ hs₀, hc0, mul_zero, add_zero, mul_eq_zero] at hd1
    rw [hprod2, hz'_eq s₀ hs₀, hc0, mul_zero, sub_zero, mul_eq_zero] at hd2
    have hx''0 := hd1.resolve_left (exp_ne_zero _)
    have hy''0 := hd2.resolve_left (exp_ne_zero _)
    have hκ0 := hγ.frenet.solGeodesicCurvature_sq_eq hs₀
    rw [hγ.curvature_eq s₀ hs₀, hx''0, hy''0, hz'_eq s₀ hs₀, hc0, hz''_eq s₀ hs₀] at hκ0
    have hn0 := hN3 s₀ hs₀
    rw [hγ.frenet.frameCoord3_solPrincipalNormal_eq hs₀, hγ.curvature_eq s₀ hs₀,
      hz''_eq s₀ hs₀] at hn0
    have hdiff_xy : 0 - exp (2 * (γ s₀).z) * deriv (fun r ↦ (γ r).x) s₀ ^ 2 +
        exp (-2 * (γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀ ^ 2 = 0 := by
      rcases mul_eq_zero.1 hn0 with hainv | h0
      · exfalso; exact inv_ne_zero hγ.curvature_pos_const.ne' hainv
      · exact h0
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hκ0
    nlinarith [hγ.curvature_pos_const]
  have h1c : 0 < 1 - c₁ ^ 2 := sub_pos.2 hc₁1
  have hr_pos : 0 < √((1 - c₁ ^ 2) / 2) := sqrt_pos.2 (by linarith)
  let P1 : ℝ[X] := X ^ 2 - C ((1 - c₁ ^ 2) / 2)
  have hP1 : P1 ≠ 0 := fun h0 ↦ by
    have h2 := congr_arg (fun q : ℝ[X] ↦ q.coeff 2) h0
    simp [P1] at h2
  have hf1 : ContDiffOn ℝ ∞ (fun s ↦ exp (γ s).z * deriv (fun r ↦ (γ r).x) s) U :=
    hz.exp.mul hx1
  have hf2 : ContDiffOn ℝ ∞ (fun s ↦ exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s) U :=
    hz.neg.exp.mul hy1
  have hsub1 := subsingleton_of_isPreconnected_finite (hconn.image _ hf1.continuousOn)
    ((P1.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1, IsRoot, ← hsy]
      simp only [P1, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      exact (hxy_sq s hs).1)
  have hsub2 := subsingleton_of_isPreconnected_finite (hconn.image _ hf2.continuousOn)
    ((P1.roots.toFinset.finite_toSet).subset fun y ⟨s, hs, hsy⟩ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP1, IsRoot, ← hsy]
      simp only [P1, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
      exact (hxy_sq s hs).2)
  set αx := exp (γ s₀).z * deriv (fun r ↦ (γ r).x) s₀
  set αy := exp (-(γ s₀).z) * deriv (fun r ↦ (γ r).y) s₀
  set σx := αx / √((1 - c₁ ^ 2) / 2)
  set σy := αy / √((1 - c₁ ^ 2) / 2)
  have hσx : σx ^ 2 = 1 := by
    rw [div_pow, sq_sqrt (by linarith), (hxy_sq s₀ hs₀).1, div_self (by linarith)]
  have hσy : σy ^ 2 = 1 := by
    rw [div_pow, sq_sqrt (by linarith), (hxy_sq s₀ hs₀).2, div_self (by linarith)]
  have hexp_z : ∀ s ∈ U, exp (γ s).z = √c₂ * exp (c₁ * s) := fun s hs ↦ by
    rw [hz_eq s hs, exp_add, mul_comm ((1 : ℝ) / 2) (log c₂), exp_mul, exp_log hc₂]
    have hhalf : c₂ ^ ((1 : ℝ) / 2) = √c₂ := (sqrt_eq_rpow c₂).symm
    rw [hhalf]
  have hexp_nz : ∀ s ∈ U, exp (-(γ s).z) = (√c₂)⁻¹ * exp (-c₁ * s) := fun s hs ↦ by
    rw [exp_neg, hexp_z s hs, mul_inv, ← exp_neg, neg_mul]
  have hsc2_ne : √c₂ ≠ 0 := sqrt_ne_zero'.2 hc₂
  have hx'_eq : ∀ s ∈ U, deriv (fun r ↦ (γ r).x) s =
      σx * √(1 - c₁ ^ 2) / √(2 * c₂) * exp (-c₁ * s) := fun s hs ↦ by
    have hc : exp (γ s).z * deriv (fun r ↦ (γ r).x) s = αx :=
      hsub1 ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
    have hαx : αx = σx * √((1 - c₁ ^ 2) / 2) := (div_mul_cancel₀ αx hr_pos.ne').symm
    rw [hαx, hexp_z s hs] at hc
    have h1 : deriv (fun r ↦ (γ r).x) s =
        (σx * √((1 - c₁ ^ 2) / 2)) * (√c₂)⁻¹ * exp (-c₁ * s) := by
      have he : exp (c₁ * s) * exp (-c₁ * s) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
      calc deriv (fun r ↦ (γ r).x) s
          = (√c₂ * exp (c₁ * s) * deriv (fun r ↦ (γ r).x) s) * (√c₂)⁻¹ * exp (-c₁ * s) := by
              calc deriv (fun r ↦ (γ r).x) s
                  = deriv (fun r ↦ (γ r).x) s * (√c₂ * (√c₂)⁻¹) *
                      (exp (c₁ * s) * exp (-c₁ * s)) := by rw [mul_inv_cancel₀ hsc2_ne, he]; ring
                _ = _ := by ring
        _ = (σx * √((1 - c₁ ^ 2) / 2)) * (√c₂)⁻¹ * exp (-c₁ * s) := by rw [hc]
    rw [h1, sqrt_div h1c.le, sqrt_mul (by norm_num) c₂]
    field_simp [hsc2_ne]
  have hy'_eq : ∀ s ∈ U, deriv (fun r ↦ (γ r).y) s =
      σy * √((1 - c₁ ^ 2) * c₂) / √2 * exp (c₁ * s) := fun s hs ↦ by
    have hc : exp (-(γ s).z) * deriv (fun r ↦ (γ r).y) s = αy :=
      hsub2 ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
    have hαy : αy = σy * √((1 - c₁ ^ 2) / 2) := (div_mul_cancel₀ αy hr_pos.ne').symm
    rw [hαy, hexp_nz s hs] at hc
    have h1 : deriv (fun r ↦ (γ r).y) s =
        (σy * √((1 - c₁ ^ 2) / 2)) * √c₂ * exp (c₁ * s) := by
      have he : exp (-c₁ * s) * exp (c₁ * s) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
      calc deriv (fun r ↦ (γ r).y) s
          = ((√c₂)⁻¹ * exp (-c₁ * s) * deriv (fun r ↦ (γ r).y) s) * √c₂ * exp (c₁ * s) := by
              calc deriv (fun r ↦ (γ r).y) s
                  = deriv (fun r ↦ (γ r).y) s * ((√c₂)⁻¹ * √c₂) *
                      (exp (-c₁ * s) * exp (c₁ * s)) := by rw [inv_mul_cancel₀ hsc2_ne, he]; ring
                _ = _ := by ring
        _ = (σy * √((1 - c₁ ^ 2) / 2)) * √c₂ * exp (c₁ * s) := by rw [hc]
    rw [h1, sqrt_div h1c.le, sqrt_mul h1c.le c₂]
    ring
  set cx := (γ s₀).x - (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)) * exp (-c₁ * s₀))
  set cy := (γ s₀).y - (σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2) * exp (c₁ * s₀))
  have hx_eq : ∀ s ∈ U, (γ s).x = (expHelix σx σy c₁ c₂ cx cy s).x := fun s hs ↦ by
    have hdiff : ContDiffOn ℝ ∞ (fun r ↦ (γ r).x - (expHelix σx σy c₁ c₂ cx cy r).x) U := by
      simp only [x_expHelix]
      exact hx.sub (by fun_prop)
    have hder : ∀ r ∈ U, deriv (fun q ↦ (γ q).x - (expHelix σx σy c₁ c₂ cx cy q).x) r = 0 :=
      fun r hr ↦ by
        have hd1 := ((hx.differentiableOn (by simp) r hr).differentiableAt
          (hγ.frenet.isOpen.mem_nhds hr)).hasDerivAt
        have hd2 : HasDerivAt (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).x)
            ((-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂))) * (exp (-c₁ * r) * (-c₁))) r := by
          simpa only [x_expHelix, id_eq, mul_one] using
            (((hasDerivAt_id r).const_mul (-c₁)).exp.const_mul
              (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂)))).add_const cx
        have hd_sub : HasDerivAt (fun q ↦ (γ q).x - (expHelix σx σy c₁ c₂ cx cy q).x)
            (deriv (fun q ↦ (γ q).x) r -
              (-σx * √(1 - c₁ ^ 2) / (c₁ * √(2 * c₂))) * (exp (-c₁ * r) * (-c₁))) r :=
          hd1.sub hd2
        rw [hd_sub.deriv, hx'_eq r hr]
        field_simp [hc₁0]
        ring
    have hc := eq_const_of_deriv_eq_zero_on_open_preconnected hγ.frenet.isOpen hconn hdiff hder
      hs₀ s hs
    dsimp only [cx] at hc ⊢
    simp only [x_expHelix] at hc ⊢
    linarith
  have hy_eq : ∀ s ∈ U, (γ s).y = (expHelix σx σy c₁ c₂ cx cy s).y := fun s hs ↦ by
    have hdiff : ContDiffOn ℝ ∞ (fun r ↦ (γ r).y - (expHelix σx σy c₁ c₂ cx cy r).y) U := by
      simp only [y_expHelix]
      exact hy.sub (by fun_prop)
    have hder : ∀ r ∈ U, deriv (fun q ↦ (γ q).y - (expHelix σx σy c₁ c₂ cx cy q).y) r = 0 :=
      fun r hr ↦ by
        have hd1 := ((hy.differentiableOn (by simp) r hr).differentiableAt
          (hγ.frenet.isOpen.mem_nhds hr)).hasDerivAt
        have hd2 : HasDerivAt (fun r ↦ (expHelix σx σy c₁ c₂ cx cy r).y)
            ((σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2)) * (exp (c₁ * r) * c₁)) r := by
          simpa only [y_expHelix, id_eq, mul_one] using
            (((hasDerivAt_id r).const_mul c₁).exp.const_mul
              (σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2))).add_const cy
        have hd_sub : HasDerivAt (fun q ↦ (γ q).y - (expHelix σx σy c₁ c₂ cx cy q).y)
            (deriv (fun q ↦ (γ q).y) r -
              (σy * √((1 - c₁ ^ 2) * c₂) / (c₁ * √2)) * (exp (c₁ * r) * c₁)) r :=
          hd1.sub hd2
        rw [hd_sub.deriv, hy'_eq r hr]
        field_simp [hc₁0]
        ring
    have hc := eq_const_of_deriv_eq_zero_on_open_preconnected hγ.frenet.isOpen hconn hdiff hder
      hs₀ s hs
    dsimp only [cy] at hc ⊢
    simp only [y_expHelix] at hc ⊢
    linarith
  refine ⟨σx, σy, c₂, cx, cy, hσx, hσy, hc₁0, hc₁1, hc₂, fun s hs ↦ ?_⟩
  ext
  · exact hx_eq s hs
  · exact hy_eq s hs
  · rw [z_expHelix]; exact hz_eq s hs

/-- **Complete non-existence of proper triharmonic Frenet helices
(`\label{3-harmonicity-curves}`)**: On any nonempty connected open parameter set
$U \subseteq \mathbb{R}$, no Frenet helix in `Sol` satisfies `IsProperTriharmonicCurveWithin`
(`curveTritensionWithin = 0`). -/
theorem not_isProperTriharmonicHelixWithin {γ : ℝ → Sol} {U : Set ℝ} {a b : ℝ}
    (hγ : IsSolFrenetHelixOn γ U a b) (hconn : IsPreconnected U) (hU : U.Nonempty) :
    ¬ IsProperTriharmonicCurveWithin solModelWithCorners solLeviCivita γ U := by
  intro htri
  obtain ⟨s₀, hs₀⟩ := hU
  obtain ⟨c₁, _, _, hT3, _⟩ := hγ.const_frameCoord3_of_isPreconnected hconn htri
  obtain ⟨σx, σy, c₂, cx, cy, hσx, hσy, hc₁0, hc₁1, hc₂, heq⟩ :=
    hγ.eqOn_expHelix_of_frameCoord3_eq hconn ⟨s₀, hs₀⟩
      (fun s hs ↦ hγ.frameCoord3_solPrincipalNormal_eq_zero htri hs) hT3
  set γ₀ := expHelix σx σy c₁ c₂ cx cy
  obtain ⟨hhel₀, hTB₀⟩ :=
    isSolFrenetHelix_expHelix (cx := cx) (cy := cy) hσx hσy hc₁0 hc₁1 hc₂
  have hev : γ =ᶠ[𝓝 s₀] γ₀ := Filter.eventually_of_mem (hγ.frenet.isOpen.mem_nhds hs₀) heq
  have hx_ev : (fun r ↦ (γ r).x) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).x :=
    hev.mono fun r hr ↦ congr_arg Sol.x hr
  have hy_ev : (fun r ↦ (γ r).y) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).y :=
    hev.mono fun r hr ↦ congr_arg Sol.y hr
  have hz_ev : (fun r ↦ (γ r).z) =ᶠ[𝓝 s₀] fun r ↦ (γ₀ r).z :=
    hev.mono fun r hr ↦ congr_arg Sol.z hr
  have hx1_ev : deriv (fun r ↦ (γ r).x) =ᶠ[𝓝 s₀] deriv (fun r ↦ (γ₀ r).x) :=
    hx_ev.deriv
  have hy1_ev : deriv (fun r ↦ (γ r).y) =ᶠ[𝓝 s₀] deriv (fun r ↦ (γ₀ r).y) :=
    hy_ev.deriv
  have hz1_ev : deriv (fun r ↦ (γ r).z) =ᶠ[𝓝 s₀] deriv (fun r ↦ (γ₀ r).z) :=
    hz_ev.deriv
  have hx2_ev : deriv (deriv (fun r ↦ (γ r).x)) =ᶠ[𝓝 s₀] deriv (deriv (fun r ↦ (γ₀ r).x)) :=
    hx1_ev.deriv
  have hy2_ev : deriv (deriv (fun r ↦ (γ r).y)) =ᶠ[𝓝 s₀] deriv (deriv (fun r ↦ (γ₀ r).y)) :=
    hy1_ev.deriv
  have hz2_ev : deriv (deriv (fun r ↦ (γ r).z)) =ᶠ[𝓝 s₀] deriv (deriv (fun r ↦ (γ₀ r).z)) :=
    hz1_ev.deriv
  have hx3_ev : iteratedDeriv 3 (fun r ↦ (γ r).x) =ᶠ[𝓝 s₀]
      iteratedDeriv 3 (fun r ↦ (γ₀ r).x) := hx_ev.iteratedDeriv 3
  have hy3_ev : iteratedDeriv 3 (fun r ↦ (γ r).y) =ᶠ[𝓝 s₀]
      iteratedDeriv 3 (fun r ↦ (γ₀ r).y) := hy_ev.iteratedDeriv 3
  have hz3_ev : iteratedDeriv 3 (fun r ↦ (γ r).z) =ᶠ[𝓝 s₀]
      iteratedDeriv 3 (fun r ↦ (γ₀ r).z) := hz_ev.iteratedDeriv 3
  dsimp only [γ₀] at hx_ev hy_ev hz_ev hx1_ev hy1_ev hz1_ev hx2_ev hy2_ev hz2_ev
  dsimp only [γ₀] at hx3_ev hy3_ev hz3_ev
  have ha_eq : a = |c₁| * √(1 - c₁ ^ 2) := by
    have hk1 := hγ.frenet.solGeodesicCurvature_sq_eq hs₀
    have hk2 := hhel₀.frenet.solGeodesicCurvature_sq_eq (mem_univ s₀)
    rw [hγ.curvature_eq s₀ hs₀] at hk1
    rw [hhel₀.curvature_eq s₀ (mem_univ s₀),
      ← hz_ev.eq_of_nhds, ← hx1_ev.eq_of_nhds, ← hy1_ev.eq_of_nhds, ← hz1_ev.eq_of_nhds,
      ← hx2_ev.eq_of_nhds, ← hy2_ev.eq_of_nhds, ← hz2_ev.eq_of_nhds] at hk2
    have hpos2 : 0 < |c₁| * √(1 - c₁ ^ 2) := hhel₀.curvature_pos_const
    nlinarith [hγ.curvature_pos_const]
  have hb_eq : b = σx * σy * (1 - c₁ ^ 2) := by
    have ht1 := hγ.frenet.solTorsion_eq_div hs₀
    have ht2 := hhel₀.frenet.solTorsion_eq_div (mem_univ s₀)
    rw [hγ.torsion_eq s₀ hs₀, solTorsionNum_def, solTorsionDenom_def,
      hz_ev.eq_of_nhds,
      hx1_ev.eq_of_nhds, hy1_ev.eq_of_nhds, hz1_ev.eq_of_nhds,
      hx2_ev.eq_of_nhds, hy2_ev.eq_of_nhds, hz2_ev.eq_of_nhds,
      hx3_ev.eq_of_nhds, hy3_ev.eq_of_nhds, hz3_ev.eq_of_nhds] at ht1
    rw [hhel₀.torsion_eq s₀ (mem_univ s₀), solTorsionNum_def, solTorsionDenom_def] at ht2
    rw [ht1, ← ht2]
  have hB_eq : frameCoord3 (γ s₀) (solBinormal γ U s₀) =
      -(c₁ / |c₁|) * σx * σy * √(1 - c₁ ^ 2) := by
    have hb1 := hγ.frenet.frameCoord3_solBinormal_eq hs₀
    have hb2 := hhel₀.frenet.frameCoord3_solBinormal_eq (mem_univ s₀)
    rw [(hTB₀ s₀).2, hhel₀.curvature_eq s₀ (mem_univ s₀), ← hx1_ev.eq_of_nhds,
      ← hy1_ev.eq_of_nhds, ← hz1_ev.eq_of_nhds, ← hx2_ev.eq_of_nhds, ← hy2_ev.eq_of_nhds] at hb2
    rw [hb1, hγ.curvature_eq s₀ hs₀, ha_eq, hb2]
  obtain ⟨_, hN0, _⟩ :=
    (hγ.frenet.isProperTriharmonicCurveWithin_iff_frenet ⟨s₀, hs₀⟩).1 htri s₀ hs₀
  rw [hγ.triharmonicEqN_eq hs₀, hT3 s₀ hs₀, hB_eq, ha_eq, hb_eq] at hN0
  have hpos := triharmonicEqN_expHelix_pos (cx := cx) (cy := cy) hσx hσy hc₁0 hc₁1 hc₂ s₀
  obtain ⟨hhel₀', hTB₀'⟩ :=
    isSolFrenetHelix_expHelix (cx := cx) (cy := cy) hσx hσy hc₁0 hc₁1 hc₂
  rw [hhel₀'.triharmonicEqN_eq (mem_univ s₀), (hTB₀' s₀).1, (hTB₀' s₀).2] at hpos
  linarith

/-- Global specialization of `not_isProperTriharmonicHelixWithin`: no global Frenet helix in `Sol`
is proper triharmonic under `\label{3-harmonicity-curves}`. -/
theorem not_isProperTriharmonicHelix {γ : ℝ → Sol} {a b : ℝ}
    (hγ : IsSolFrenetHelix γ a b) :
    ¬ IsProperTriharmonicCurve solModelWithCorners solLeviCivita γ := by
  rw [← isProperTriharmonicCurveWithin_univ]
  exact not_isProperTriharmonicHelixWithin hγ isPreconnected_univ Set.univ_nonempty

end Papers.arxiv_2404_01963
