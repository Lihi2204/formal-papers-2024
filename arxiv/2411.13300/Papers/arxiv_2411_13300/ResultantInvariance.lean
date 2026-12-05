module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.Delineability
public import Papers.arxiv_2411_13300.ResultantDiscriminant
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Analytic.Multiset
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.MvPolynomial.Complexification
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.SymmetricPower

/-!
# Resultant Order-Invariance and Projective Delineability

This module formalizes the resultant order-invariance results of Michel et al., *On Projective
Delineability* (`arXiv:2411.13300v1`), proved entirely under standard Lean axioms:

- **McCallum (1999) Theorem 2.2** (`mccallum1999_resultant_vanishing_invariant`,
  `mccallum1999_resultant_sign_invariant`): if a resultant $\mathrm{Res}_{x_n}(f, g)$ is nonzero
  and order-invariant on a connected analytic submanifold $S \subseteq \mathbb{R}^m$, then $g$ is
  vanishing-invariant (and sign-invariant) along every continuous real root function $\eta$ of $f$
  with constant positive multiplicity.
- **Theorem 3** (`projSection_vanishing_invariant`, `theorem_resultant_projDelineable`): if
  $\mathrm{Res}_{x_n}^{p_n, q_n}(P, Q)$ is nonzero and order-invariant on a connected analytic
  submanifold $S$ and $P$ is projectively delineable on $S$, then along each projective
  $P$-section over $S$, $H^{q_n}(Q)$ either vanishes identically or never vanishes.
- **Product corollary** (`isProjDelineable_mul_of_resultant_orderInvariant`): if $P$ and $Q$ are
  both projectively delineable on a connected analytic submanifold $S$ and
  $\mathrm{Res}_{x_n}^{p_n, q_n}(P, Q)$ is nonzero and order-invariant on $S$, then $P \cdot Q$ is
  projectively delineable on $S$.
- **Example `ex:scc`** (`example_scc`): the motivating single-cell-construction example
  $P = x_1^2 + x_2^2 - 1$, $Q = x_1 x_2 - 1$ over $S = (-1, 1)$ with sample point $(-1/2, 0)$.

## Main declarations

- `Papers.arxiv_2411_13300.mccallum1999_resultant_vanishing_invariant_of_natDegree_le`,
  `Papers.arxiv_2411_13300.mccallum1999_resultant_vanishing_invariant`,
  `Papers.arxiv_2411_13300.mccallum1999_resultant_sign_invariant`
- `Papers.arxiv_2411_13300.projSection_vanishing_invariant`,
  `Papers.arxiv_2411_13300.theorem_resultant_projDelineable`
- `Papers.arxiv_2411_13300.isProjDelineable_mul_of_resultant_orderInvariant`
- `Papers.arxiv_2411_13300.example_scc`

## Source correspondence

- `intro.tex`, Section 2 (lines 36–70): Example `ex:scc`
  (`example_scc`).
- `proj-del.tex`, Section 6 (lines 272–293): McCallum (1999)
  Theorem 2.2, Theorem 3 (`theorem_resultant_projDelineable`), and the product remark
  (`isProjDelineable_mul_of_resultant_orderInvariant`).

## Formalization Notes

None.
-/

public section

open Filter Metric Polynomial Projectivization Set Topology
open scoped BigOperators ContDiff Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Local analytic and topological helpers -/

private lemma continuous_evalAt_eval {m : ℕ} {X : Type*} [TopologicalSpace X]
    (g : PolyMv m) {f : X → Fin m → ℝ} (hf : Continuous f) {η : X → ℝ} (hη : Continuous η) :
    Continuous (fun x ↦ (evalAt (f x) g).eval (η x)) := by
  have hEq : (fun x ↦ (evalAt (f x) g).eval (η x)) =
      fun x ↦ ∑ k ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.eval (f x) (g.coeff k) * (η x) ^ k := by
    funext x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_evalAt_le (f x) g))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_evalAt]
  rw [hEq]
  suffices ∀ s : Finset ℕ, Continuous (fun x ↦
      ∑ k ∈ s, MvPolynomial.eval (f x) (g.coeff k) * (η x) ^ k) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hterm : Continuous (fun x ↦ MvPolynomial.eval (f x) (g.coeff a) * (η x) ^ a) :=
      ((MvPolynomial.continuous_eval (p := g.coeff a)).comp hf).mul (hη.pow a)
    have hsum : (fun x ↦ ∑ k ∈ insert a s, MvPolynomial.eval (f x) (g.coeff k) * (η x) ^ k) =
        (fun x ↦ MvPolynomial.eval (f x) (g.coeff a) * (η x) ^ a) +
          fun x ↦ ∑ k ∈ s, MvPolynomial.eval (f x) (g.coeff k) * (η x) ^ k :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact hterm.add ih

private lemma iteratedDeriv_snd_eq_iteratedFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E × ℂ → ℂ} {U : Set (E × ℂ)} (hU : IsOpen U)
    (hh : AnalyticOnNhd ℂ h U) :
    ∀ (k : ℕ) {z : E} {t : ℂ}, (z, t) ∈ U →
      iteratedDeriv k (fun s ↦ h (z, s)) t =
        iteratedFDeriv ℂ k h (z, t) (fun _ ↦ ((0 : E), (1 : ℂ)))
  | 0, z, t, _ => by simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | k + 1, z, t, hzt => by
    rw [iteratedDeriv_succ]
    have hev : ∀ᶠ s in 𝓝 t, (z, s) ∈ U :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hU.mem_nhds hzt)
    have hEq : iteratedDeriv k (fun s ↦ h (z, s)) =ᶠ[𝓝 t]
        fun s ↦ iteratedFDeriv ℂ k h (z, s) (fun _ ↦ ((0 : E), (1 : ℂ))) := by
      filter_upwards [hev] with s hs
      exact iteratedDeriv_snd_eq_iteratedFDeriv hU hh k hs
    rw [hEq.deriv_eq]
    have hcd : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) h (z, t) := (hh (z, t) hzt).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ k h) (z, t) :=
      hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hv : HasDerivAt (fun s : ℂ ↦ (z, s)) ((0 : E), (1 : ℂ)) t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    let ev : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E × ℂ) ℂ →L[ℂ] ℂ :=
      ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E × ℂ) ℂ (fun _ ↦ ((0 : E), (1 : ℂ)))
    have hd : HasDerivAt (fun s : ℂ ↦ ev (iteratedFDeriv ℂ k h (z, s)))
        (ev (fderiv ℂ (iteratedFDeriv ℂ k h) (z, t) ((0 : E), (1 : ℂ)))) t :=
      (ev.hasFDerivAt.comp (z, t) hdiff.hasFDerivAt).comp_hasDerivAt t hv
    change deriv (fun s : ℂ ↦ ev (iteratedFDeriv ℂ k h (z, s))) t = _
    rw [hd.deriv, iteratedFDeriv_succ_apply_left]
    rfl

private lemma eventually_analyticOrderAt_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {h : E × ℂ → ℂ} {z₀ : E} {k : ℕ}
    (hh : AnalyticAt ℂ h (z₀, 0))
    (hord : analyticOrderAt (fun t : ℂ ↦ h (z₀, t)) 0 = (k : ℕ∞)) :
    ∀ᶠ z in 𝓝 z₀, analyticOrderAt (fun t : ℂ ↦ h (z, t)) 0 ≤ (k : ℕ∞) := by
  let U : Set (E × ℂ) := {p | AnalyticAt ℂ h p}
  have hU : IsOpen U := isOpen_analyticAt ℂ h
  have hhU : AnalyticOnNhd ℂ h U := fun _ hp ↦ hp
  have hslice_an : AnalyticAt ℂ (fun t : ℂ ↦ h (z₀, t)) 0 :=
    hh.comp (AnalyticAt.prod analyticAt_const analyticAt_id)
  have hval₀ : iteratedFDeriv ℂ k h (z₀, 0) (fun _ ↦ ((0 : E), (1 : ℂ))) ≠ 0 := by
    rw [← iteratedDeriv_snd_eq_iteratedFDeriv hU hhU k hh]
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hslice_an).1 hord).2
  have hcont_f : ContinuousAt (iteratedFDeriv ℂ k h) (z₀, 0) :=
    (hh.contDiffAt (n := (k : WithTop ℕ∞))).continuousAt_iteratedFDeriv le_rfl
  let ev : ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E × ℂ) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ E × ℂ) ℂ (fun _ ↦ ((0 : E), (1 : ℂ)))
  have hcomp : ContinuousAt (fun z : E ↦ iteratedFDeriv ℂ k h (z, 0)) z₀ :=
    ContinuousAt.comp hcont_f (continuousAt_id.prodMk continuousAt_const)
  have hcont_z : ContinuousAt (fun z : E ↦ ev (iteratedFDeriv ℂ k h (z, 0))) z₀ :=
    ev.continuous.continuousAt.comp hcomp
  have hev_U : ∀ᶠ z in 𝓝 z₀, (z, (0 : ℂ)) ∈ U :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hU.mem_nhds hh)
  filter_upwards [hcont_z.eventually_ne hval₀, hev_U] with z hz_ne hz_U
  have hslice_z : AnalyticAt ℂ (fun t : ℂ ↦ h (z, t)) 0 :=
    hz_U.comp (AnalyticAt.prod analyticAt_const analyticAt_id)
  have hder_ne : iteratedDeriv k (fun t : ℂ ↦ h (z, t)) 0 ≠ 0 := by
    rwa [iteratedDeriv_snd_eq_iteratedFDeriv hU hhU k hz_U]
  by_contra hlt
  push Not at hlt
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t : ℂ ↦ h (z, t)) 0 := by
    cases h : analyticOrderAt (fun t : ℂ ↦ h (z, t)) 0 with
    | top => simp
    | coe n => rw [h] at hlt; exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.1 hlt)
  exact hder_ne
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hslice_z).1 hle k (Nat.lt_succ_self k))

private lemma analyticAt_mvPoly_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (w₀ : Fin m → ℂ) :
    AnalyticAt ℂ (fun w : Fin m → ℂ ↦ MvPolynomial.eval w p) w₀ :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit ↦ ℂ) ()).analyticAt _).comp
    (TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ p) w₀ trivial)

private lemma analyticAt_resultant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → ℂ[X]} {m n : ℕ} {w₀ : E}
    (hF : ∀ k ≤ m, AnalyticAt ℂ (fun w ↦ (F w).coeff k) w₀)
    (hG : ∀ k ≤ n, AnalyticAt ℂ (fun w ↦ (G w).coeff k) w₀) :
    AnalyticAt ℂ (fun w ↦ Polynomial.resultant (F w) (G w) m n) w₀ := by
  have hentry : ∀ i j : Fin (m + n),
      AnalyticAt ℂ (fun w ↦ Polynomial.sylvester (F w) (G w) m n i j) w₀ := by
    intro i j
    by_cases hj : (j : ℕ) < m
    · rw [show (fun w ↦ Polynomial.sylvester (F w) (G w) m n i j) =
          fun w ↦ if (j : ℕ) ≤ i ∧ (i : ℕ) ≤ j + n then (G w).coeff (i - j) else 0 from
        funext fun w ↦ Polynomial.sylvester_apply_of_lt (F w) (G w) i j hj]
      by_cases hcond : (j : ℕ) ≤ i ∧ (i : ℕ) ≤ j + n
      · simp only [hcond]; exact hG (i - j) (by omega)
      · simp only [hcond]; exact analyticAt_const
    · have hle : m ≤ (j : ℕ) := Nat.le_of_not_lt hj
      rw [show (fun w ↦ Polynomial.sylvester (F w) (G w) m n i j) =
          fun w ↦ if (j : ℕ) ≤ i + m ∧ (i : ℕ) ≤ j then (F w).coeff (i + m - j) else 0 from
        funext fun w ↦ Polynomial.sylvester_apply_of_le (F w) (G w) i j hle]
      by_cases hcond : (j : ℕ) ≤ i + m ∧ (i : ℕ) ≤ j
      · simp only [hcond]; exact hF (i + m - j) (by omega)
      · simp only [hcond]; exact analyticAt_const
  have hdet : (fun w ↦ Polynomial.resultant (F w) (G w) m n) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin (m + n)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin (m + n), Polynomial.sylvester (F w) (G w) m n (σ i) i := by
    funext w; rw [Polynomial.resultant, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hentry (σ i) i)

private lemma multiset_rel_ball_filter {α₀ : ℂ} {ε : ℝ} [DecidableEq ℂ]
    [DecidablePred (· ∈ Metric.ball α₀ ε)] (hε : 0 < ε) {s t : Multiset ℂ}
    (hsep : ∀ a ∈ s, a = α₀ ∨ 3 * ε ≤ ‖a - α₀‖)
    (hrel : s.Rel (fun a b ↦ ‖a - b‖ < ε) t) :
    (∀ b ∈ t, dist b α₀ < ε ∨ 2 * ε < dist b α₀) ∧
      (t.filter (· ∈ Metric.ball α₀ ε)).card = s.count α₀ := by
  induction hrel with
  | zero => simp
  | @cons a b s t hab hst ih =>
    obtain ⟨hdist, hcard⟩ := ih fun x hx ↦ hsep x (Multiset.mem_cons_of_mem hx)
    rcases hsep a (Multiset.mem_cons_self a s) with rfl | hfar
    · have hb_in : dist b a < ε := by rw [dist_eq_norm, norm_sub_rev]; exact hab
      exact ⟨fun x hx ↦ (Multiset.mem_cons.1 hx).elim (fun h ↦ Or.inl (h ▸ hb_in)) (hdist x),
        by rw [Multiset.filter_cons_of_pos _ (Metric.mem_ball.2 hb_in), Multiset.card_cons,
          Multiset.count_cons_self, hcard]⟩
    · have hb_far : 2 * ε < dist b α₀ := by
        have htri : ‖a - α₀‖ ≤ ‖a - b‖ + ‖b - α₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - α₀)
        rw [dist_eq_norm]; linarith
      have hb_not : b ∉ Metric.ball α₀ ε := by rw [Metric.mem_ball]; linarith
      have ha_ne : a ≠ α₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hfar; linarith
      exact ⟨fun x hx ↦ (Multiset.mem_cons.1 hx).elim (fun h ↦ Or.inr (h ▸ hb_far)) (hdist x),
        by rw [Multiset.filter_cons_of_neg _ hb_not, Multiset.count_cons_of_ne ha_ne.symm, hcard]⟩

private lemma multiset_eq_replicate_of_count_eq_card {α : Type*} [DecidableEq α]
    {M : Multiset α} {a : α} {k : ℕ} (hcard : M.card = k) (hcnt : M.count a = k) :
    M = Multiset.replicate k a := by
  have hle : Multiset.replicate k a ≤ M := Multiset.le_iff_count.2 fun x ↦ by
    by_cases hx : x = a
    · subst hx; simp [hcnt]
    · simp [Multiset.count_replicate, Ne.symm hx]
  exact (Multiset.eq_of_le_of_card_le hle (by simp [hcard])).symm

private lemma eval_complexify_eq_evalAt {m : ℕ} (x : Fin m → ℝ) (P : PolyMv m) :
    P.map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun i ↦ (x i : ℂ))) =
      (evalAt x P).map Complex.ofRealHom := by
  rw [evalAt_def, Polynomial.map_map]
  congr 1
  exact MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)

private lemma exists_connected_submanifold_nhd {m d : ℕ} {S U : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) {s : Fin m → ℝ} (hsS : s ∈ S) (hsU : s ∈ U)
    (hU : IsOpen U) :
    ∃ (V : Set (Fin m → ℝ)), IsOpen V ∧ s ∈ V ∧ V ⊆ U ∧
      TauCeti.IsAnalyticSubmanifold d (S ∩ V) ∧ IsPreconnected (S ∩ V) := by
  obtain ⟨e, hse, he⟩ := hS.exists_isAnalyticChart s hsS
  have hes_t : e s ∈ e.target := e.map_source hse
  have hpre : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e s) :=
    Filter.inter_mem (e.open_target.mem_nhds hes_t)
      ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hes_t)).preimage_mem_nhds
        (by rw [e.left_inv hse]; exact hU.mem_nhds hsU))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let B : Set (Fin m → ℝ) := Metric.ball (e s) r
  let V : Set (Fin m → ℝ) := e.source ∩ e ⁻¹' B
  have hV_open : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hsV : s ∈ V := ⟨hse, Metric.mem_ball_self hr⟩
  have hVU : V ⊆ U := fun x hx ↦ by simpa [e.left_inv hx.1] using (hball hx.2).2
  let L : Set (Fin m → ℝ) := {y | ∀ i : Fin m, d ≤ i.val → y i = 0}
  have hL_conv : Convex ℝ L := fun y₁ hy₁ y₂ hy₂ a b _ _ _ i hi ↦ by simp [hy₁ i hi, hy₂ i hi]
  have himg : e.symm '' (B ∩ L) = S ∩ V := by
    ext x
    refine ⟨?_, fun ⟨hxS, hxs, hxB⟩ ↦ ⟨e x, ⟨hxB, (he.mem_iff hxs).1 hxS⟩, e.left_inv hxs⟩⟩
    rintro ⟨y, ⟨hyB, hyL⟩, rfl⟩
    have hyt : y ∈ e.target := (hball hyB).1
    have hxs : e.symm y ∈ e.source := e.map_target hyt
    have he_eq : e (e.symm y) = y := e.right_inv hyt
    exact ⟨(he.mem_iff hxs).2 (fun i hi ↦ by rw [he_eq]; exact hyL i hi), hxs, by simpa [he_eq]⟩
  have hconn : IsPreconnected (S ∩ V) := by
    rw [← himg]
    exact (((convex_ball (e s) r).inter hL_conv).isPreconnected).image e.symm
      (e.continuousOn_symm.mono fun y hy ↦ (hball hy.1).1)
  exact ⟨V, hV_open, hsV, hVU, hS.inter hV_open ⟨s, hsS, hsV⟩, hconn⟩

/-! ### McCallum (1999) Theorem 2.2 -/

/-- Generalized McCallum (1999) Theorem 2.2: for a fixed degree bound `q ≥ g.natDegree`, if the
leading coefficient of $f$ never vanishes on a connected analytic submanifold
$S \subseteq \mathbb{R}^m$, $\eta : S \to \mathbb{R}$ is a continuous root function of $f$ with
constant positive multiplicity $m_l$, and $\mathrm{Res}_{x_n}^{p, q}(f, g)$ is nonzero and
order-invariant on $S$, then $g(\mathbf{x}, \eta(\mathbf{x}))$ either vanishes identically on $S$
or never vanishes on $S$. -/
theorem mccallum1999_resultant_vanishing_invariant_of_natDegree_le {m d q m_l : ℕ}
    {S : Set (Fin m → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {f g : PolyMv m} (hg_deg : g.natDegree ≤ q)
    (hf_lc : ∀ x ∈ S, MvPolynomial.eval x (f.coeff f.natDegree) ≠ 0)
    {η : S → ℝ} (hη_cont : Continuous η) (hm_pos : 0 < m_l)
    (hη_mult : ∀ x : S, (evalAt x.1 f).rootMultiplicity (η x) = m_l)
    (hR_ne : Polynomial.resultant f g f.natDegree q ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant f g f.natDegree q).orderAt x =
        (Polynomial.resultant f g f.natDegree q).orderAt y) :
    (∀ x : S, (evalAt x.1 g).eval (η x) = 0) ∨ (∀ x : S, (evalAt x.1 g).eval (η x) ≠ 0) := by
  classical
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
  let Ω : Set S := {x : S | (evalAt x.1 g).eval (η x) = 0}
  have hΩ_closed : IsClosed Ω :=
    isClosed_singleton.preimage (continuous_evalAt_eval g continuous_subtype_val hη_cont)
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_eventually]
    intro x₀ hx₀
    change (evalAt x₀.1 g).eval (η x₀) = 0 at hx₀
    set p : ℕ := f.natDegree
    set R : MvPoly m := Polynomial.resultant f g p q
    let emb : (Fin m → ℝ) → (Fin m → ℂ) := fun x i ↦ (x i : ℂ)
    set w₀ : Fin m → ℂ := emb x₀.1
    let Fc : (Fin m → ℂ) → ℂ[X] := fun w ↦
      f.map (MvPolynomial.eval₂Hom Complex.ofRealHom w)
    let Gc : (Fin m → ℂ) → ℂ[X] := fun w ↦
      g.map (MvPolynomial.eval₂Hom Complex.ofRealHom w)
    have hFc_emb : ∀ x, Fc (emb x) = (evalAt x f).map Complex.ofRealHom := fun x ↦
      eval_complexify_eq_evalAt x f
    have hGc_emb : ∀ x, Gc (emb x) = (evalAt x g).map Complex.ofRealHom := fun x ↦
      eval_complexify_eq_evalAt x g
    have hFc_an : ∀ k w, AnalyticAt ℂ (fun z ↦ (Fc z).coeff k) w := fun k w ↦ by
      have hEq : (fun z ↦ (Fc z).coeff k) =
          fun z ↦ MvPolynomial.eval z ((f.coeff k).map Complex.ofRealHom) :=
        funext fun z ↦ by simp [Fc, Polynomial.coeff_map, MvPolynomial.eval_map]
      rw [hEq]; exact analyticAt_mvPoly_eval _ w
    have hGc_an : ∀ k w, AnalyticAt ℂ (fun z ↦ (Gc z).coeff k) w := fun k w ↦ by
      have hEq : (fun z ↦ (Gc z).coeff k) =
          fun z ↦ MvPolynomial.eval z ((g.coeff k).map Complex.ofRealHom) :=
        funext fun z ↦ by simp [Gc, Polynomial.coeff_map, MvPolynomial.eval_map]
      rw [hEq]; exact analyticAt_mvPoly_eval _ w
    have hFc_deg_le : ∀ w, (Fc w).natDegree ≤ p := fun _ ↦ Polynomial.natDegree_map_le
    have hGc_deg_le : ∀ w, (Gc w).natDegree ≤ q := fun _ ↦ Polynomial.natDegree_map_le.trans hg_deg
    have hFc_res : ∀ w, Polynomial.resultant (Fc w) (Gc w) p q =
        MvPolynomial.eval w (R.map Complex.ofRealHom) := fun w ↦ by
      rw [Polynomial.resultant_map_map, MvPolynomial.eval_map]; rfl
    have hFc_lc_real : ∀ x : S, (Fc (emb x.1)).coeff p ≠ 0 := fun x ↦ by
      rw [hFc_emb, Polynomial.coeff_map, coeff_evalAt]
      exact Complex.ofReal_ne_zero.2 (hf_lc x.1 x.2)
    obtain ⟨δ₀, hδ₀, hball_lc⟩ := Metric.eventually_nhds_iff_ball.1
      ((hFc_an p w₀).continuousAt.eventually_ne (hFc_lc_real x₀))
    let coeffVec : (Fin m → ℂ) → (Fin p → ℂ) := fun w i ↦ ((Fc w).coeff p)⁻¹ * (Fc w).coeff i.1
    let Fhat : (Fin m → ℂ) → ℂ[X] := fun w ↦ TauCeti.Polynomial.monicOfCoeff (coeffVec w)
    have hcoeffVec_an : AnalyticOnNhd ℂ coeffVec (Metric.ball w₀ δ₀) := fun w hw ↦
      analyticAt_pi_iff.2 fun i ↦ ((hFc_an p w).inv (hball_lc w hw)).mul (hFc_an i.1 w)
    have hFc_eq : ∀ w, (Fc w).coeff p ≠ 0 → Fc w = Polynomial.C ((Fc w).coeff p) * Fhat w := by
      intro w hlc
      ext k
      rw [Polynomial.coeff_C_mul]
      by_cases hkp : k < p
      · rw [TauCeti.Polynomial.coeff_monicOfCoeff (coeffVec w) ⟨k, hkp⟩]
        simp [coeffVec, mul_inv_cancel_left₀ hlc]
      · by_cases hkeq : k = p
        · subst hkeq; rw [TauCeti.Polynomial.coeff_monicOfCoeff_self, mul_one]
        · have hgt : p < k := by omega
          have h1 : (Fc w).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hFc_deg_le w) hgt)
          have h2 : (Fhat w).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact hgt)
          rw [h1, h2, mul_zero]
    have hFhat_mult : ∀ x : S, (Fhat (emb x.1)).rootMultiplicity (η x : ℂ) = m_l := fun x ↦ by
      have h1 : (Fc (emb x.1)).rootMultiplicity (η x : ℂ) =
          (Fhat (emb x.1)).rootMultiplicity (η x : ℂ) := by
        rw [hFc_eq _ (hFc_lc_real x), Polynomial.rootMultiplicity_C_mul (hFc_lc_real x)]
      have h2 := Polynomial.eq_rootMultiplicity_map (p := evalAt x.1 f)
        (f := Complex.ofRealHom) Complex.ofReal_injective (η x)
      rw [← h1, hFc_emb]
      exact h2.symm.trans (hη_mult x)
    set α₀ : ℂ := (η x₀ : ℂ)
    have hFhat₀_monic : (Fhat w₀).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
    have hFhat₀_deg : (Fhat w₀).natDegree = p := TauCeti.Polynomial.natDegree_monicOfCoeff _
    have hm_le_p : m_l ≤ p := by
      rw [← hFhat_mult x₀, ← hFhat₀_deg, ← Polynomial.count_roots]
      exact (Multiset.count_le_card α₀ _).trans (Polynomial.card_roots' _)
    -- Separation radius `ε > 0` around `α₀`
    let S_other : Finset ℂ := (Fhat w₀).roots.toFinset.erase α₀
    obtain ⟨ε, hε, hsep⟩ : ∃ ε : ℝ, 0 < ε ∧
        ∀ β ∈ (Fhat w₀).roots, β = α₀ ∨ 3 * ε ≤ ‖β - α₀‖ := by
      by_cases hne : S_other.Nonempty
      · let dmin := S_other.inf' hne (fun β ↦ ‖β - α₀‖)
        have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hne).2 fun β hβ ↦
          norm_sub_pos_iff.2 (Finset.ne_of_mem_erase hβ)
        refine ⟨dmin / 3, by linarith, fun β hβ ↦ ?_⟩
        by_cases hβα : β = α₀
        · exact Or.inl hβα
        · right
          have hle : dmin ≤ ‖β - α₀‖ := Finset.inf'_le (fun z ↦ ‖z - α₀‖)
            (Finset.mem_erase.2 ⟨hβα, Multiset.mem_toFinset.2 hβ⟩)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, zero_lt_one, fun β hβ ↦ Or.inl ?_⟩
        by_contra hβα
        have hmem : β ∈ S_other := Finset.mem_erase.2 ⟨hβα, Multiset.mem_toFinset.2 hβ⟩
        simp [hne] at hmem
    -- Continuity of roots near `w₀`
    obtain ⟨δ_r, hδ_r, hrel_r⟩ :=
      Polynomial.Monic.exists_rel_roots_norm_sub_lt hFhat₀_monic hε
    have hcoeff_ev : ∀ᶠ w in 𝓝 w₀, ∀ i < p, ‖(Fhat w).coeff i - (Fhat w₀).coeff i‖ < δ_r := by
      have hev : ∀ᶠ w in 𝓝 w₀, dist (coeffVec w) (coeffVec w₀) < δ_r :=
        (hcoeffVec_an w₀ (Metric.mem_ball_self hδ₀)).continuousAt.eventually
          (Metric.ball_mem_nhds _ hδ_r)
      filter_upwards [hev] with w hw i hi
      rw [TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨i, hi⟩,
        TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨i, hi⟩, ← dist_eq_norm]
      exact lt_of_le_of_lt (dist_le_pi_dist (coeffVec w) (coeffVec w₀) (⟨i, hi⟩ : Fin p)) hw
    obtain ⟨δ_c, hδ_c, hball_c⟩ := Metric.eventually_nhds_iff_ball.1 hcoeff_ev
    set δ₁ : ℝ := min δ₀ δ_c
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ_c
    have hδ₁_le₀ : δ₁ ≤ δ₀ := min_le_left _ _
    have hrel_ball : ∀ w ∈ Metric.ball w₀ δ₁,
        (Fhat w₀).roots.Rel (fun a b ↦ ‖a - b‖ < ε) (Fhat w).roots := fun w hw ↦
      hrel_r (Fhat w) (TauCeti.Polynomial.monic_monicOfCoeff _)
        (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff, hFhat₀_deg])
        (fun i hi ↦ hball_c w (Metric.ball_subset_ball (min_le_right _ _) hw) i
          (by rwa [← hFhat₀_deg]))
    -- Local factorization `H₁ * H₂ = R_ℂ` on `ball w₀ δ₁`
    let U₁ : Set ℂ := Metric.ball α₀ ε
    let U₂ : Set ℂ := (Metric.ball α₀ ε)ᶜ
    let M₁ : (Fin m → ℂ) → Multiset ℂ := fun w ↦ (Fhat w).roots.filter (· ∈ U₁)
    let M₂ : (Fin m → ℂ) → Multiset ℂ :=
      fun w ↦ @Multiset.filter ℂ (· ∈ U₂) (Classical.decPred (· ∈ U₂)) (Fhat w).roots
    have hM_add : ∀ w, M₁ w + M₂ w = (Fhat w).roots := fun w ↦ by
      have h2 : M₂ w = (Fhat w).roots.filter (fun x ↦ ¬ x ∈ U₁) :=
        @Multiset.filter_congr _ (· ∈ U₂) (fun x ↦ ¬ x ∈ U₁)
          (Classical.decPred (· ∈ U₂)) _ (Fhat w).roots fun _ _ ↦ Iff.rfl
      rw [h2]
      exact Multiset.filter_add_not (fun x ↦ x ∈ U₁) (Fhat w).roots
    have hM_props : ∀ w ∈ Metric.ball w₀ δ₁,
        (∀ z ∈ (Fhat w).roots, z ∉ frontier U₁) ∧
        (M₁ w).card = m_l ∧ (M₂ w).card = p - m_l := by
      intro w hw
      obtain ⟨hdist, hcard₁⟩ := multiset_rel_ball_filter hε hsep (hrel_ball w hw)
      have hc1 : (M₁ w).card = m_l := hcard₁.trans (by rw [Polynomial.count_roots, hFhat_mult x₀])
      have htot : (Fhat w).roots.card = p := by
        rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (Fhat w)),
          TauCeti.Polynomial.natDegree_monicOfCoeff]
      have hsum : (M₁ w).card + (M₂ w).card = p := by
        rw [← Multiset.card_add, hM_add w, htot]
      refine ⟨fun z hz hfr ↦ ?_, hc1, by omega⟩
      rcases hdist z hz with hlt | hgt
      · exact hfr.2 (by rwa [Metric.isOpen_ball.interior_eq])
      · have hcl : z ∈ Metric.closedBall α₀ ε := Metric.closure_ball_subset_closedBall hfr.1
        rw [Metric.mem_closedBall] at hcl; linarith
    let f₁ : (Fin m → ℂ) → ℂ[X] := fun w ↦ Polynomial.ofMultiset (M₁ w)
    let f₂ : (Fin m → ℂ) → ℂ[X] := fun w ↦ Polynomial.ofMultiset (M₂ w)
    have hf_prod : ∀ w ∈ Metric.ball w₀ δ₁, f₁ w * f₂ w = Fhat w := fun w _ ↦ by
      rw [show f₁ w * f₂ w = Polynomial.ofMultiset (M₁ w + M₂ w) from
        (AddChar.map_add_eq_mul (Polynomial.ofMultiset (R := ℂ)) (M₁ w) (M₂ w)).symm,
        hM_add w]
      have htot : (Fhat w).roots.card = (Fhat w).natDegree :=
        (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (Fhat w))).symm
      simpa [Polynomial.ofMultiset] using
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          (TauCeti.Polynomial.monic_monicOfCoeff (coeffVec w)) htot
    have hf₁_deg : ∀ w ∈ Metric.ball w₀ δ₁, (f₁ w).natDegree = m_l := fun w hw ↦ by
      obtain ⟨_, hc1, _⟩ := hM_props w hw
      have hto : (Sym.toMonic (⟨M₁ w, hc1⟩ : Sym ℂ m_l) : ℂ[X]) = f₁ w := Sym.coe_toMonic _
      rw [← hto]
      exact Sym.natDegree_toMonic ⟨M₁ w, hc1⟩
    have hf₂_deg : ∀ w ∈ Metric.ball w₀ δ₁, (f₂ w).natDegree = p - m_l := fun w hw ↦ by
      obtain ⟨_, _, hc2⟩ := hM_props w hw
      have hto : (Sym.toMonic (⟨M₂ w, hc2⟩ : Sym ℂ (p - m_l)) : ℂ[X]) = f₂ w := Sym.coe_toMonic _
      rw [← hto]
      exact Sym.natDegree_toMonic ⟨M₂ w, hc2⟩
    let H₁ : (Fin m → ℂ) → ℂ := fun w ↦ Polynomial.resultant (f₁ w) (Gc w) m_l q
    let H₂ : (Fin m → ℂ) → ℂ := fun w ↦
      ((Fc w).coeff p) ^ q * Polynomial.resultant (f₂ w) (Gc w) (p - m_l) q
    have hM_esymm_an : ∀ (U : Set ℂ),
        (∀ w ∈ Metric.ball w₀ δ₁, ∀ z ∈ (Fhat w).roots, z ∉ frontier U) →
        ∀ w ∈ Metric.ball w₀ δ₁, ∀ r : ℕ,
          AnalyticAt ℂ (fun z ↦ ((Fhat z).roots.filter (· ∈ U)).esymm r) w := by
      intro U hU w hw r
      refine TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow r fun j _ _ ↦ ?_
      have hmem_sym : ∀ z ∈ (Sym.coeffEquiv ℂ p).symm (coeffVec w), z ∉ frontier U := fun z hz ↦ by
        rw [← Sym.mem_coe, Sym.coeffEquiv_symm_apply] at hz; exact hU w hw z hz
      have hroot_sum := (Sym.analyticAt_sum_map_filter_coeffEquiv_symm (U := U)
        (g := fun t : ℂ ↦ t ^ j) hmem_sym (fun _ _ _ ↦ analyticAt_id.pow j)).comp
        (hcoeffVec_an w (Metric.ball_subset_ball hδ₁_le₀ hw))
      exact hroot_sum.congr (Filter.Eventually.of_forall fun z ↦ by
        simp [Fhat, Sym.coeffEquiv_symm_apply])
    have hpart_an : ∀ (U : Set ℂ) (n : ℕ),
        (∀ w ∈ Metric.ball w₀ δ₁, ∀ z ∈ (Fhat w).roots, z ∉ frontier U) →
        (∀ w ∈ Metric.ball w₀ δ₁, ((Fhat w).roots.filter (· ∈ U)).card = n) →
        AnalyticOnNhd ℂ (fun w ↦ Polynomial.resultant
          (Polynomial.ofMultiset ((Fhat w).roots.filter (· ∈ U))) (Gc w) n q)
          (Metric.ball w₀ δ₁) := by
      intro U n hU hcard w hw
      refine analyticAt_resultant (fun k hk ↦ ?_) (fun k _ ↦ hGc_an k w)
      have hev : (fun z ↦ (Polynomial.ofMultiset ((Fhat z).roots.filter (· ∈ U))).coeff k) =ᶠ[𝓝 w]
          fun z ↦ (-1 : ℂ) ^ (n - k) * ((Fhat z).roots.filter (· ∈ U)).esymm (n - k) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        have hto :
            (Sym.toMonic (⟨(Fhat z).roots.filter (· ∈ U), hcard z hz⟩ : Sym ℂ n) : ℂ[X]) =
              Polynomial.ofMultiset ((Fhat z).roots.filter (· ∈ U)) := Sym.coe_toMonic _
        rw [← hto]
        exact Sym.coeff_toMonic ⟨_, hcard z hz⟩ hk
      exact (analyticAt_const.mul (hM_esymm_an U hU w hw (n - k))).congr hev.symm
    have hH₁_an : AnalyticOnNhd ℂ H₁ (Metric.ball w₀ δ₁) :=
      hpart_an U₁ m_l (fun z hz ↦ (hM_props z hz).1) (fun z hz ↦ (hM_props z hz).2.1)
    have hH₂_an : AnalyticOnNhd ℂ H₂ (Metric.ball w₀ δ₁) := fun w hw ↦
      ((hFc_an p w).pow q).mul
        (hpart_an U₂ (p - m_l)
          (fun z hz ζ hζ ↦ by rw [frontier_compl]; exact (hM_props z hz).1 ζ hζ)
          (fun z hz ↦ (hM_props z hz).2.2) w hw)
    have hH_mul : ∀ w ∈ Metric.ball w₀ δ₁,
        H₁ w * H₂ w = MvPolynomial.eval w (R.map Complex.ofRealHom) := fun w hw ↦ by
      rw [← hFc_res w, hFc_eq w (hball_lc w (Metric.ball_subset_ball hδ₁_le₀ hw)),
        Polynomial.resultant_C_mul_left, ← hf_prod w hw]
      have hres_mul := Polynomial.resultant_mul_left_of_natDegree_le
        (le_of_eq (hf₁_deg w hw)) (le_of_eq (hf₂_deg w hw)) (hGc_deg_le w)
      rw [Nat.add_sub_of_le hm_le_p] at hres_mul
      rw [hres_mul]; dsimp only [H₁, H₂]; ring
    have hH₁_real : ∀ x : S, emb x.1 ∈ Metric.ball w₀ δ₁ → dist (η x : ℂ) α₀ < ε →
        H₁ (emb x.1) = (((evalAt x.1 g).eval (η x) : ℝ) : ℂ) ^ m_l := by
      intro x hx_ball hη_ball
      have hcnt : (M₁ (emb x.1)).count (η x : ℂ) = m_l := by
        rw [Multiset.count_filter_of_pos (Metric.mem_ball.2 hη_ball), Polynomial.count_roots,
          hFhat_mult x]
      have hM1_eq : M₁ (emb x.1) = Multiset.replicate m_l (η x : ℂ) :=
        multiset_eq_replicate_of_count_eq_card (hM_props _ hx_ball).2.1 hcnt
      have hf1_eq : f₁ (emb x.1) = (Polynomial.X - Polynomial.C (η x : ℂ)) ^ m_l := by
        simp [f₁, hM1_eq]
      rw [show H₁ (emb x.1) = Polynomial.resultant (f₁ (emb x.1)) (Gc (emb x.1)) m_l q from rfl,
        hf1_eq, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ (hGc_deg_le _),
        hGc_emb x.1, Polynomial.eval_map]
      exact congrArg (· ^ m_l) (Polynomial.eval₂_at_apply Complex.ofRealHom (η x))
    -- Chart complexification and order-invariance of `R`
    obtain ⟨e, hx₀_e, he⟩ := hS.exists_isAnalyticChart x₀.1 x₀.2
    set a : Fin d → ℝ := TauCeti.firstCoords ℝ m d (e x₀.1)
    let φ : (Fin d → ℝ) → Fin m → ℝ := fun u ↦ e.symm (TauCeti.firstCoords ℝ d m u)
    have hR_ne_top : R.orderAt x₀.1 ≠ ⊤ := fun htop ↦
      hR_ne ((MvPolynomial.orderAt_eq_top_iff).1 htop)
    obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, R.orderAt x₀.1 = (r : ℕ∞) :=
      (WithTop.ne_top_iff_exists.1 hR_ne_top).imp fun _ hr ↦ hr.symm
    have hR_ev : ∀ᶠ u in 𝓝 a, R.orderAt (φ u) = (r : ℕ∞) := by
      filter_upwards [he.eventually_symm_firstCoords_mem hx₀_e x₀.2] with u hu
      rw [hR_ord (φ u) hu.2 x₀.1 x₀.2, hr_eq]
    obtain ⟨ρ, hρ, Φ, V, _, hV_dense, hΦ_an, hΦ_real, _, hV_spec⟩ :=
      MvPolynomial.exists_complexification_dense_open_directions_eval_add_smul_eq_pow_mul
        R (he.analyticAt_symm_firstCoords hx₀_e x₀.2) hR_ev
    obtain ⟨v, hv⟩ := hV_dense.nonempty
    obtain ⟨r₀, hr₀, hr₀_le, u, hu_an, hu_spec⟩ := hV_spec v hv
    let emb_d : (Fin d → ℝ) → (Fin d → ℂ) := fun z j ↦ (z j : ℂ)
    set a_ℂ : Fin d → ℂ := emb_d a
    set v_ℂ : Fin m → ℂ := emb v
    have hΦ_a : Φ a_ℂ = w₀ := by
      rw [hΦ_real a (Metric.mem_ball_self hρ)]
      funext i
      exact congrArg (Complex.ofReal)
        (congrFun (he.symm_firstCoords_firstCoords_apply hx₀_e x₀.2) i)
    have hmap_cont : ContinuousAt (fun p : (Fin d → ℂ) × ℂ ↦ Φ p.1 + p.2 • v_ℂ) (a_ℂ, 0) :=
      (((hΦ_an a_ℂ (Metric.mem_ball_self hρ)).continuousAt).comp continuousAt_fst).add
        (continuousAt_snd.smul continuousAt_const)
    obtain ⟨r_m, hr_m, hball_m⟩ := Metric.eventually_nhds_iff_ball.1
      (hmap_cont.preimage_mem_nhds (by simpa [hΦ_a] using Metric.ball_mem_nhds w₀ hδ₁))
    set r₁ : ℝ := min r₀ r_m
    have hr₁ : 0 < r₁ := lt_min hr₀ hr_m
    have hpoly_in : ∀ p ∈ Metric.ball a_ℂ r₁ ×ˢ Metric.ball (0 : ℂ) r₁,
        Φ p.1 + p.2 • v_ℂ ∈ Metric.ball w₀ δ₁ := fun p hp ↦ hball_m p (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.1 hp.1) (min_le_right _ _),
        lt_of_lt_of_le (Metric.mem_ball.1 hp.2) (min_le_right _ _)⟩)
    have hpoly_sub : Metric.ball a_ℂ r₁ ×ˢ Metric.ball (0 : ℂ) r₁ ⊆
        Metric.ball a_ℂ r₀ ×ˢ Metric.ball (0 : ℂ) r₀ :=
      Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _))
        (Metric.ball_subset_ball (min_le_left _ _))
    let h₁ : (Fin d → ℂ) × ℂ → ℂ := fun p ↦ H₁ (Φ p.1 + p.2 • v_ℂ)
    let h₂ : (Fin d → ℂ) × ℂ → ℂ := fun p ↦ H₂ (Φ p.1 + p.2 • v_ℂ)
    have hmap_an : AnalyticOnNhd ℂ (fun p : (Fin d → ℂ) × ℂ ↦ Φ p.1 + p.2 • v_ℂ)
        (Metric.ball a_ℂ r₁ ×ˢ Metric.ball (0 : ℂ) r₁) := fun p hp ↦
      ((hΦ_an p.1 (Metric.ball_subset_ball ((min_le_left _ _).trans hr₀_le) hp.1)).comp
        analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
    have hh₁_an : AnalyticOnNhd ℂ h₁ (Metric.ball a_ℂ r₁ ×ˢ Metric.ball (0 : ℂ) r₁) :=
      fun p hp ↦ AnalyticAt.comp (f := fun q : (Fin d → ℂ) × ℂ ↦ Φ q.1 + q.2 • v_ℂ)
        (hH₁_an _ (hpoly_in p hp)) (hmap_an p hp)
    have hh₂_an : AnalyticOnNhd ℂ h₂ (Metric.ball a_ℂ r₁ ×ˢ Metric.ball (0 : ℂ) r₁) :=
      fun p hp ↦ AnalyticAt.comp (f := fun q : (Fin d → ℂ) × ℂ ↦ Φ q.1 + q.2 • v_ℂ)
        (hH₂_an _ (hpoly_in p hp)) (hmap_an p hp)
    have hord_sum : ∀ z ∈ Metric.ball a_ℂ r₁,
        analyticOrderAt (fun t : ℂ ↦ h₁ (z, t)) 0 +
          analyticOrderAt (fun t : ℂ ↦ h₂ (z, t)) 0 = (r : ℕ∞) := by
      intro z hz
      have h1_an : AnalyticAt ℂ (fun t : ℂ ↦ h₁ (z, t)) 0 :=
        (hh₁_an (z, 0) ⟨hz, Metric.mem_ball_self hr₁⟩).comp
          (AnalyticAt.prod analyticAt_const analyticAt_id)
      have h2_an : AnalyticAt ℂ (fun t : ℂ ↦ h₂ (z, t)) 0 :=
        (hh₂_an (z, 0) ⟨hz, Metric.mem_ball_self hr₁⟩).comp
          (AnalyticAt.prod analyticAt_const analyticAt_id)
      have hu_slice : AnalyticAt ℂ (fun t : ℂ ↦ u (z, t)) 0 :=
        (hu_an (z, 0) (hpoly_sub ⟨hz, Metric.mem_ball_self hr₁⟩)).comp
          (AnalyticAt.prod analyticAt_const analyticAt_id)
      have hmul_ev : (fun t : ℂ ↦ h₁ (z, t)) * (fun t : ℂ ↦ h₂ (z, t)) =ᶠ[𝓝 0]
          fun t : ℂ ↦ (t - 0) ^ r • u (z, t) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₁] with t ht
        change h₁ (z, t) * h₂ (z, t) = (t - 0) ^ r • u (z, t)
        rw [sub_zero, smul_eq_mul, hH_mul _ (hpoly_in (z, t) ⟨hz, ht⟩),
          (hu_spec (z, t) (hpoly_sub ⟨hz, ht⟩)).2]
      rw [← analyticOrderAt_mul h1_an h2_an, analyticOrderAt_congr hmul_ev]
      have hprod_an : AnalyticAt ℂ (fun t : ℂ ↦ (t - 0) ^ r • u (z, t)) 0 :=
        ((analyticAt_id.sub analyticAt_const).pow r).smul hu_slice
      exact (hprod_an.analyticOrderAt_eq_natCast).2
        ⟨fun t ↦ u (z, t), hu_slice, (hu_spec (z, 0) (hpoly_sub ⟨hz, Metric.mem_ball_self hr₁⟩)).1,
          Filter.Eventually.of_forall fun _ ↦ rfl⟩
    have hsum_a := hord_sum a_ℂ (Metric.mem_ball_self hr₁)
    obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, analyticOrderAt (fun t : ℂ ↦ h₁ (a_ℂ, t)) 0 = (k₁ : ℕ∞) := by
      cases h : analyticOrderAt (fun t : ℂ ↦ h₁ (a_ℂ, t)) 0 with
      | top => rw [h, top_add] at hsum_a; exact (ENat.top_ne_natCast r hsum_a).elim
      | coe n => exact ⟨n, rfl⟩
    obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, analyticOrderAt (fun t : ℂ ↦ h₂ (a_ℂ, t)) 0 = (k₂ : ℕ∞) := by
      cases h : analyticOrderAt (fun t : ℂ ↦ h₂ (a_ℂ, t)) 0 with
      | top => rw [h, add_top] at hsum_a; exact (ENat.top_ne_natCast r hsum_a).elim
      | coe n => exact ⟨n, rfl⟩
    have hk_sum : k₁ + k₂ = r := by rw [hk₁, hk₂] at hsum_a; exact_mod_cast hsum_a
    have hk₁_ne : k₁ ≠ 0 := by
      have h0 : h₁ (a_ℂ, 0) = 0 := by
        dsimp only [h₁]
        rw [zero_smul, add_zero, hΦ_a,
          hH₁_real x₀ (Metric.mem_ball_self hδ₁) (by simp [α₀, hε]), hx₀,
          Complex.ofReal_zero, zero_pow hm_pos.ne']
      have h1_a_an : AnalyticAt ℂ (fun t : ℂ ↦ h₁ (a_ℂ, t)) 0 :=
        (hh₁_an (a_ℂ, 0) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩).comp
          (AnalyticAt.prod analyticAt_const analyticAt_id)
      have hne := (h1_a_an.analyticOrderAt_ne_zero).2 h0
      rw [hk₁] at hne; exact_mod_cast hne
    have hev_h₁_zero : ∀ᶠ z in 𝓝 a_ℂ, h₁ (z, 0) = 0 := by
      filter_upwards [Metric.ball_mem_nhds a_ℂ hr₁,
        eventually_analyticOrderAt_le
          (hh₁_an (a_ℂ, 0) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩) hk₁,
        eventually_analyticOrderAt_le
          (hh₂_an (a_ℂ, 0) ⟨Metric.mem_ball_self hr₁, Metric.mem_ball_self hr₁⟩) hk₂]
        with z hz hle₁ hle₂
      have hord_eq : analyticOrderAt (fun t : ℂ ↦ h₁ (z, t)) 0 = (k₁ : ℕ∞) := by
        refine le_antisymm hle₁ ?_
        by_contra hlt; push Not at hlt
        have hlt_sum := ENat.add_lt_add_of_lt_of_le
          (ne_top_of_le_ne_top WithTop.coe_ne_top hle₂) hlt hle₂
        rw [hord_sum z hz, ← Nat.cast_add, hk_sum] at hlt_sum
        exact lt_irrefl _ hlt_sum
      exact apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun t : ℂ ↦ h₁ (z, t))
        (by rw [hord_eq]; exact_mod_cast hk₁_ne)
    -- Pull back from `𝓝 a_ℂ` to `𝓝 x₀` on `S`
    let u_of : S → Fin d → ℝ := fun x ↦ TauCeti.firstCoords ℝ m d (e x.1)
    have hu_cont : ContinuousAt u_of x₀ :=
      (TauCeti.firstCoords ℝ m d).continuous.continuousAt.comp
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hx₀_e)).comp
          continuous_subtype_val.continuousAt)
    have hemb_d_cont : Continuous emb_d :=
      continuous_pi fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)
    have hemb_cont : Continuous emb :=
      continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)
    filter_upwards [
      continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hx₀_e),
      hu_cont.preimage_mem_nhds (Metric.ball_mem_nhds a hρ),
      (hemb_d_cont.continuousAt.comp hu_cont).eventually hev_h₁_zero,
      (hemb_cont.continuousAt.comp continuous_subtype_val.continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds w₀ hδ₁),
      (Complex.continuous_ofReal.comp hη_cont).continuousAt.eventually
        (Metric.ball_mem_nhds α₀ hε)]
      with x hxe hxu hx0 hxb hxη
    have hΦu : Φ (emb_d (u_of x)) = emb x.1 := by
      rw [hΦ_real (u_of x) hxu]
      change (fun i ↦ (φ (u_of x) i : ℂ)) = emb x.1
      simp [he.symm_firstCoords_firstCoords_apply hxe x.2, φ, u_of, emb]
    have hpow0 : (((evalAt x.1 g).eval (η x) : ℝ) : ℂ) ^ m_l = 0 := by
      rw [← hH₁_real x hxb hxη, ← hΦu]
      simpa [h₁] using hx0
    exact Complex.ofReal_eq_zero.1 (eq_zero_of_pow_eq_zero hpow0)
  rcases isClopen_iff.1 ⟨hΩ_closed, hΩ_open⟩ with hEmpty | hUniv
  · exact Or.inr fun x h0 ↦ by have : x ∈ (∅ : Set S) := hEmpty ▸ h0; exact this
  · exact Or.inl fun x ↦ by have : x ∈ Ω := hUniv.symm ▸ Set.mem_univ x; exact this

/-- McCallum (1999) Theorem 2.2 (vanishing invariance): if the leading coefficient of $f$ never
vanishes on a connected analytic submanifold $S \subseteq \mathbb{R}^m$, $\eta : S \to \mathbb{R}$
is a continuous root function of $f$ with constant positive multiplicity $m_l$, and
$\mathrm{Res}_{x_n}(f, g)$ is nonzero and order-invariant on $S$, then $g(\mathbf{x},
\eta(\mathbf{x}))$ either vanishes identically on $S$ or never vanishes on $S$. -/
theorem mccallum1999_resultant_vanishing_invariant {m d m_l : ℕ}
    {S : Set (Fin m → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {f g : PolyMv m}
    (hf_lc : ∀ x ∈ S, MvPolynomial.eval x (f.coeff f.natDegree) ≠ 0)
    {η : S → ℝ} (hη_cont : Continuous η) (hm_pos : 0 < m_l)
    (hη_mult : ∀ x : S, (evalAt x.1 f).rootMultiplicity (η x) = m_l)
    (hR_ne : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant f g f.natDegree g.natDegree).orderAt x =
        (Polynomial.resultant f g f.natDegree g.natDegree).orderAt y) :
    (∀ x : S, (evalAt x.1 g).eval (η x) = 0) ∨ (∀ x : S, (evalAt x.1 g).eval (η x) ≠ 0) :=
  mccallum1999_resultant_vanishing_invariant_of_natDegree_le hS hconn le_rfl hf_lc hη_cont
    hm_pos hη_mult hR_ne hR_ord

/-- McCallum (1999) Theorem 2.2 (sign invariance): under the hypotheses of
`mccallum1999_resultant_vanishing_invariant`, $g(\mathbf{x}, \eta(\mathbf{x}))$ is sign-invariant
on $S$: everywhere strictly positive, everywhere strictly negative, or identically zero. -/
theorem mccallum1999_resultant_sign_invariant {m d m_l : ℕ}
    {S : Set (Fin m → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {f g : PolyMv m}
    (hf_lc : ∀ x ∈ S, MvPolynomial.eval x (f.coeff f.natDegree) ≠ 0)
    {η : S → ℝ} (hη_cont : Continuous η) (hm_pos : 0 < m_l)
    (hη_mult : ∀ x : S, (evalAt x.1 f).rootMultiplicity (η x) = m_l)
    (hR_ne : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant f g f.natDegree g.natDegree).orderAt x =
        (Polynomial.resultant f g f.natDegree g.natDegree).orderAt y) :
    (∀ x : S, 0 < (evalAt x.1 g).eval (η x)) ∨
      (∀ x : S, (evalAt x.1 g).eval (η x) < 0) ∨
      (∀ x : S, (evalAt x.1 g).eval (η x) = 0) := by
  rcases mccallum1999_resultant_vanishing_invariant hS hconn hf_lc hη_cont hm_pos hη_mult
      hR_ne hR_ord with hzero | hne
  · exact Or.inr (Or.inr hzero)
  · have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
    have hF_cont : Continuous (fun x : S ↦ (evalAt x.1 g).eval (η x)) :=
      continuous_evalAt_eval g continuous_subtype_val hη_cont
    let Upos : Set S := {x : S | 0 < (evalAt x.1 g).eval (η x)}
    have hcompl : Uposᶜ = {x : S | (evalAt x.1 g).eval (η x) < 0} := by
      ext x
      simp only [Upos, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun hle ↦ lt_of_le_of_ne hle (hne x), le_of_lt⟩
    have hpos_clopen : IsClopen Upos :=
      ⟨by rw [← isOpen_compl_iff, hcompl]; exact isOpen_Iio.preimage hF_cont,
        isOpen_Ioi.preimage hF_cont⟩
    rcases isClopen_iff.1 hpos_clopen with hEmpty | hUniv
    · refine Or.inr (Or.inl fun x ↦ ?_)
      have hx : x ∈ Uposᶜ := by rw [hEmpty]; exact Set.mem_compl (Set.notMem_empty x)
      rwa [hcompl] at hx
    · exact Or.inl fun x ↦ by have hx : x ∈ Upos := hUniv.symm ▸ Set.mem_univ x; exact hx

/-! ### Projective Resultant Order-Invariance -/

/-- Section-level vanishing invariance for a projective resultant: along any continuous projective
$P$-section $\theta : S \to \mathbb{RP}^1$ of constant positive projective root multiplicity on a
connected analytic submanifold $S$, if $\mathrm{Res}_{x_n}^{p_n, q_n}(P, Q)$ is nonzero and
order-invariant on $S$, then $H^{q_n}(Q)$ either vanishes everywhere along $\theta$ or nowhere
along $\theta$. -/
theorem projSection_vanishing_invariant {m d m_l : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {P Q : PolyMv m} {θ : S → RP1} (hθ_cont : Continuous θ) (hm_pos : 0 < m_l)
    (hθ_mult : ∀ x : S, projRootMultPoly P.natDegree (evalAt x.1 P) (θ x) = m_l)
    (hR_ne : Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x =
        (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt y) :
    (∀ x : S, IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ x)) ∨
      (∀ x : S, ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ x)) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
  let Ω : Set S := {x : S | IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ x)}
  have hcl_sub_int : closure Ω ⊆ interior Ω := by
    intro s hs_cl
    have hPs_ne : evalAt s.1 P ≠ 0 := fun h0 ↦ by
      have hm := hθ_mult s
      rw [h0, projRootMultPoly_def, homogenize_zero, projRootMult_zero] at hm; omega
    have hhom_ne : homogenize P.natDegree (evalAt s.1 P) ≠ 0 := fun h0 ↦
      hPs_ne (by rw [← pullback_homogenize (natDegree_evalAt_le s.1 P), h0, map_zero])
    obtain ⟨A, hAdet, hAcol⟩ :=
      exists_sl2_eval_first_col_ne_zero (isHomogeneous_homogenize P.natDegree (evalAt s.1 P))
        hhom_ne
    let PA : PolyMv m := actPoly (liftMat m A.1) P.natDegree P
    let QA : PolyMv m := actPoly (liftMat m A.1) Q.natDegree Q
    have hPA_lc_s : MvPolynomial.eval s.1 (PA.coeff P.natDegree) ≠ 0 := by
      rw [← coeff_evalAt, evalAt_actPoly, coeff_actPoly_top]; exact hAcol
    have hPA_deg : PA.natDegree = P.natDegree :=
      le_antisymm (natDegree_actPoly_le _ _ _) (Polynomial.le_natDegree_of_ne_zero fun h0 ↦
        hPA_lc_s (by rw [h0, map_zero]))
    have hQA_deg : QA.natDegree ≤ Q.natDegree := natDegree_actPoly_le _ _ _
    let U : Set (Fin m → ℝ) := {x | MvPolynomial.eval x (PA.coeff P.natDegree) ≠ 0}
    have hU_open : IsOpen U :=
      isOpen_ne.preimage (MvPolynomial.continuous_eval (p := PA.coeff P.natDegree))
    obtain ⟨V, hV_open, hsV, hVU, hN_sub, hN_conn⟩ :=
      exists_connected_submanifold_nhd hS s.2 hPA_lc_s hU_open
    let N : Set (Fin m → ℝ) := S ∩ V
    have hPA_lc_N : ∀ x ∈ N, MvPolynomial.eval x (PA.coeff PA.natDegree) ≠ 0 := fun x hx ↦ by
      rw [hPA_deg]; exact hVU hx.2
    let ι : N → S := fun x ↦ ⟨x.1, x.2.1⟩
    have hmu_ne_inf : ∀ x : N, muA A⁻¹ (θ (ι x)) ≠ infty := by
      intro x hinf
      have hxne : evalAt x.1 P ≠ 0 := fun h0 ↦ by
        have hm := hθ_mult (ι x)
        rw [h0, projRootMultPoly_def, homogenize_zero, projRootMult_zero] at hm; omega
      have hrootP : IsProjRootPoly P.natDegree (evalAt x.1 P) (θ (ι x)) := by
        rw [← projRootMultPoly_pos_iff (natDegree_evalAt_le x.1 P) hxne, hθ_mult (ι x)]
        exact hm_pos
      have hrootPA : IsProjRootPoly P.natDegree (evalAt x.1 PA) infty := by
        rw [evalAt_actPoly, isProjRootPoly_actPoly_iff]
        have hmu : muA A infty = θ (ι x) := by
          rw [← hinf, ← muA_mul, mul_inv_cancel, muA_one]
        rwa [hmu]
      have hlc0 : MvPolynomial.eval x.1 (PA.coeff P.natDegree) = 0 := by
        rw [← coeff_evalAt]
        exact (isProjRootPoly_infty_iff ((natDegree_evalAt_le x.1 PA).trans hPA_deg.le)).1 hrootPA
      exact hVU x.2.2 hlc0
    let η : N → ℝ := fun x ↦ phiInv ⟨muA A⁻¹ (θ (ι x)), hmu_ne_inf x⟩
    have hη_cont : Continuous η :=
      continuous_phiInv.comp
        (((muA A⁻¹).continuous.comp
          (hθ_cont.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _)
    have hθ_eq : ∀ x : N, θ (ι x) = muA A (phi (η x)) := fun x ↦ by
      change θ (ι x) = muA A (phi (phiInv ⟨muA A⁻¹ (θ (ι x)), hmu_ne_inf x⟩))
      rw [phi_phiInv, ← muA_mul, mul_inv_cancel, muA_one]
    have hη_mult : ∀ x : N, (evalAt x.1 PA).rootMultiplicity (η x) = m_l := fun x ↦ by
      have hPAx_ne : evalAt x.1 PA ≠ 0 := fun h0 ↦ by
        have hlc := hPA_lc_N x.1 x.2
        rw [← coeff_evalAt, h0, Polynomial.coeff_zero] at hlc; exact hlc rfl
      rw [← projRootMultPoly_phi ((natDegree_evalAt_le x.1 PA).trans hPA_deg.le) hPAx_ne,
        evalAt_actPoly, projRootMultPoly_actPoly, ← hθ_eq x, hθ_mult (ι x)]
    have hres_eq : Polynomial.resultant PA QA PA.natDegree Q.natDegree =
        Polynomial.resultant P Q P.natDegree Q.natDegree := by
      rw [hPA_deg, resultant_actPoly le_rfl le_rfl (liftMat m A.1), liftMat_det, hAdet,
        map_one, one_pow, one_mul]
    have hQA_iff : ∀ x : N, (evalAt x.1 QA).eval (η x) = 0 ↔ ι x ∈ Ω := fun x ↦ by
      change (evalAt x.1 QA).IsRoot (η x) ↔ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ (ι x))
      rw [← isProjRootPoly_phi_iff ((natDegree_evalAt_le x.1 QA).trans hQA_deg),
        evalAt_actPoly, isProjRootPoly_actPoly_iff, ← hθ_eq x]
    let Ns : Set S := Subtype.val ⁻¹' V
    have hNs_open : IsOpen Ns := hV_open.preimage continuous_subtype_val
    obtain ⟨s₀, hs₀_Ns, hs₀_Ω⟩ := (_root_.mem_closure_iff.1 hs_cl) Ns hNs_open hsV
    have hN_dich := mccallum1999_resultant_vanishing_invariant_of_natDegree_le hN_sub hN_conn
      hQA_deg hPA_lc_N hη_cont hm_pos hη_mult (by rwa [hres_eq])
      (fun x hx y hy ↦ by rw [hres_eq]; exact hR_ord x hx.1 y hy.1)
    have hN_zero : ∀ x : N, (evalAt x.1 QA).eval (η x) = 0 := hN_dich.resolve_right fun hne ↦
      hne ⟨s₀.1, s₀.2, hs₀_Ns⟩ ((hQA_iff ⟨s₀.1, s₀.2, hs₀_Ns⟩).2 hs₀_Ω)
    exact mem_interior.2 ⟨Ns, fun x hx ↦ (hQA_iff ⟨x.1, x.2, hx⟩).1 (hN_zero ⟨x.1, x.2, hx⟩),
      hNs_open, hsV⟩
  have hΩ_clopen : IsClopen Ω :=
    ⟨closure_subset_iff_isClosed.1 (hcl_sub_int.trans interior_subset),
      isOpen_iff_mem_nhds.2 fun _ hx ↦
        mem_interior_iff_mem_nhds.1 (hcl_sub_int (subset_closure hx))⟩
  rcases isClopen_iff.1 hΩ_clopen with hEmpty | hUniv
  · exact Or.inr fun x hx ↦ by have : x ∈ (∅ : Set S) := hEmpty ▸ hx; exact this
  · exact Or.inl fun x ↦ by have : x ∈ Ω := hUniv.symm ▸ Set.mem_univ x; exact this

/-- Projective resultant vanishing invariance on a projectively delineable polynomial: let
$S \subseteq \mathbb{R}^m$ be a connected analytic submanifold and
$P, Q \in \mathbb{R}[\mathbf{x}; x_n]$. Assume $P$ is projectively delineable over $S$ and
$\mathrm{Res}_{x_n}^{p_n, q_n}(P, Q)$ is nonzero and order-invariant over $S$. Then along each
projective $P$-section over $S$, either $H^{q_n}(Q)$ vanishes identically or it never vanishes. -/
theorem theorem_resultant_projDelineable {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {P Q : PolyMv m} (hP : IsProjDelineable P S)
    (hR_ne : Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x =
        (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt y) :
    ∃ (k : ℕ) (θ : Fin k → S → RP1) (mult : Fin k → ℕ),
      (∀ i, Continuous (θ i)) ∧
      Pairwise (fun i j ↦ ∀ x : S, θ i x ≠ θ j x) ∧
      zeroSetProj P S = ⋃ i : Fin k, graphOn S (θ i) ∧
      (∀ i, 0 < mult i ∧ ∀ x : S, projRootMultPoly P.natDegree (evalAt x.1 P) (θ i x) = mult i) ∧
      ∀ i, (∀ x : S, IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ i x)) ∨
        (∀ x : S, ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ i x)) := by
  rcases hP with ⟨k, θ, mult, hcont, hpw, hzero, hmult⟩
  exact ⟨k, θ, mult, hcont, hpw, hzero, hmult, fun i ↦
    projSection_vanishing_invariant hS hconn (hcont i) (hmult i).1 (hmult i).2 hR_ne hR_ord⟩

/-! ### Projective Delineability of Products -/

/-- Projective delineability of a product via resultant order-invariance: if $P$ and $Q$ are both
projectively delineable on a connected analytic submanifold $S \subseteq \mathbb{R}^m$ and
$\mathrm{Res}_{x_n}^{p_n, q_n}(P, Q)$ is nonzero and order-invariant on $S$, then $P \cdot Q$ is
projectively delineable on $S$. -/
theorem isProjDelineable_mul_of_resultant_orderInvariant {m d : ℕ} {S : Set (Fin m → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    {P Q : PolyMv m} (hP : IsProjDelineable P S) (hQ : IsProjDelineable Q S)
    (hR_ne : Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x =
        (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt y) :
    IsProjDelineable (P * Q) S := by
  classical
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hconn
  have hP_ne : ∀ x ∈ S, evalAt x P ≠ 0 := evalAt_ne_zero_of_isProjDelineable hP
  have hQ_ne : ∀ x ∈ S, evalAt x Q ≠ 0 := evalAt_ne_zero_of_isProjDelineable hQ
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  have hdeg_mul : (P * Q).natDegree = P.natDegree + Q.natDegree :=
    Polynomial.natDegree_mul (fun h0 ↦ hP_ne x₀ hx₀ (by simp [h0]))
      (fun h0 ↦ hQ_ne x₀ hx₀ (by simp [h0]))
  rcases hP with ⟨kP, θP, multP, hP_cont, hP_pw, hP_zero, hP_mult⟩
  rcases hQ with ⟨kQ, θQ, multQ, hQ_cont, hQ_pw, hQ_zero, hQ_mult⟩
  have hpair_dich : ∀ (i : Fin kP) (j : Fin kQ),
      (∀ x : S, θP i x = θQ j x) ∨ (∀ x : S, θP i x ≠ θQ j x) := by
    intro i j
    rcases projSection_vanishing_invariant hS hconn (hP_cont i) (hP_mult i).1
        (hP_mult i).2 hR_ne hR_ord with hall | hnone
    · have hcover : ∀ x : S, ∃ j' : Fin kQ, θP i x = θQ j' x := fun x ↦ by
        obtain ⟨j', _, hj'⟩ := mem_iUnion.1 (hQ_zero ▸ show (x.1, θP i x) ∈ zeroSetProj Q S from
          ⟨x.2, hall x⟩)
        exact ⟨j', hj'⟩
      let E : Set S := {x : S | θP i x = θQ j x}
      have hE_compl : Eᶜ = ⋃ j' : {j' : Fin kQ // j' ≠ j}, {x : S | θP i x = θQ j'.1 x} := by
        ext x
        simp only [E, mem_compl_iff, mem_ofPred_eq, mem_iUnion, Subtype.exists]
        refine ⟨fun hne ↦ let ⟨j', hj'⟩ := hcover x; ⟨j', fun h ↦ hne (h ▸ hj'), hj'⟩,
          fun ⟨j', hj'ne, hj'eq⟩ heq ↦ hQ_pw hj'ne x (hj'eq.symm.trans heq)⟩
      have hE_clopen : IsClopen E := ⟨isClosed_eq (hP_cont i) (hQ_cont j), by
        rw [← isClosed_compl_iff, hE_compl]
        exact isClosed_iUnion_of_finite fun j' ↦ isClosed_eq (hP_cont i) (hQ_cont j'.1)⟩
      rcases isClopen_iff.1 hE_clopen with hEmpty | hUniv
      · exact Or.inr fun x hx ↦ by have : x ∈ (∅ : Set S) := hEmpty ▸ hx; exact this
      · exact Or.inl fun x ↦ by have : x ∈ E := hUniv.symm ▸ Set.mem_univ x; exact this
    · refine Or.inr fun x heq ↦ hnone x ?_
      have hmem : (x.1, θQ j x) ∈ zeroSetProj Q S := by
        rw [hQ_zero, mem_iUnion]; exact ⟨j, x.2, rfl⟩
      exact heq.symm ▸ hmem.2
  let J : Type := {j : Fin kQ // ∀ i : Fin kP, ∀ x : S, θP i x ≠ θQ j x}
  let kQ' : ℕ := Fintype.card J
  let eIdx : Fin (kP + kQ') ≃ Fin kP ⊕ J :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin kP)) (Fintype.equivFin J).symm)
  let θSum : Fin kP ⊕ J → S → RP1 := Sum.elim θP (fun j ↦ θQ j.1)
  let multSum : Fin kP ⊕ J → ℕ := Sum.elim
    (fun i ↦ if h : ∃ j : Fin kQ, ∀ x : S, θP i x = θQ j x then multP i + multQ h.choose
      else multP i)
    (fun j ↦ multQ j.1)
  have hhom_mul : ∀ x ∈ S, homogenize (P * Q).natDegree (evalAt x (P * Q)) =
      homogenize P.natDegree (evalAt x P) * homogenize Q.natDegree (evalAt x Q) := fun x _ ↦ by
    rw [hdeg_mul, evalAt_mul, homogenize_mul (natDegree_evalAt_le x P) (natDegree_evalAt_le x Q)]
  have hmult_add : ∀ (x : S) (p : RP1),
      projRootMultPoly (P * Q).natDegree (evalAt x.1 (P * Q)) p =
        projRootMultPoly P.natDegree (evalAt x.1 P) p +
          projRootMultPoly Q.natDegree (evalAt x.1 Q) p := fun x p ↦ by
    have hhomP : homogenize P.natDegree (evalAt x.1 P) ≠ 0 := fun h0 ↦
      hP_ne x.1 x.2 (by rw [← pullback_homogenize (natDegree_evalAt_le x.1 P), h0, map_zero])
    have hhomQ : homogenize Q.natDegree (evalAt x.1 Q) ≠ 0 := fun h0 ↦
      hQ_ne x.1 x.2 (by rw [← pullback_homogenize (natDegree_evalAt_le x.1 Q), h0, map_zero])
    rw [projRootMultPoly_def, hhom_mul x.1 x.2, hdeg_mul,
      projRootMult_mul (isHomogeneous_homogenize P.natDegree (evalAt x.1 P))
        (isHomogeneous_homogenize Q.natDegree (evalAt x.1 Q)) hhomP hhomQ p,
      projRootMultPoly_def, projRootMultPoly_def]
  refine ⟨kP + kQ', fun idx ↦ θSum (eIdx idx), fun idx ↦ multSum (eIdx idx), ?_, ?_, ?_, ?_⟩
  · intro idx
    rcases h : eIdx idx with i | j
    · simpa [θSum, h] using hP_cont i
    · simpa [θSum, h] using hQ_cont j.1
  · intro idx₁ idx₂ hne x
    have hne' : eIdx idx₁ ≠ eIdx idx₂ := eIdx.injective.ne hne
    rcases h1 : eIdx idx₁ with i₁ | j₁ <;> rcases h2 : eIdx idx₂ with i₂ | j₂
    · simp only [h1, h2, θSum, Sum.elim_inl]
      exact hP_pw (fun h ↦ hne' (by rw [h1, h2, h])) x
    · simp only [h1, h2, θSum, Sum.elim_inl, Sum.elim_inr]
      exact j₂.2 i₁ x
    · simp only [h1, h2, θSum, Sum.elim_inl, Sum.elim_inr]
      exact (j₁.2 i₂ x).symm
    · simp only [h1, h2, θSum, Sum.elim_inr]
      exact hQ_pw (fun h ↦ hne' (by rw [h1, h2]; exact congrArg Sum.inr (Subtype.ext h))) x
  · ext ⟨x, p⟩
    simp only [mem_zeroSetProj_iff, mem_iUnion, mem_graphOn_iff]
    constructor
    · rintro ⟨hx, hr⟩
      rw [isProjRootPoly_def, hhom_mul x hx,
        isProjRoot_mul_iff (isHomogeneous_homogenize P.natDegree (evalAt x P))
          (isHomogeneous_homogenize Q.natDegree (evalAt x Q))] at hr
      rcases hr with hrP | hrQ
      · obtain ⟨i, _, hi⟩ := mem_iUnion.1 (hP_zero ▸ show (x, p) ∈ zeroSetProj P S from ⟨hx, hrP⟩)
        exact ⟨eIdx.symm (Sum.inl i), hx, by simpa [θSum] using hi⟩
      · obtain ⟨j, _, hj⟩ := mem_iUnion.1 (hQ_zero ▸ show (x, p) ∈ zeroSetProj Q S from ⟨hx, hrQ⟩)
        by_cases hJ : ∀ i : Fin kP, ∀ y : S, θP i y ≠ θQ j y
        · exact ⟨eIdx.symm (Sum.inr ⟨j, hJ⟩), hx, by simpa [θSum] using hj⟩
        · push Not at hJ
          obtain ⟨i, y, hiy⟩ := hJ
          have heq_all := (hpair_dich i j).resolve_right (fun hne ↦ hne y hiy)
          exact ⟨eIdx.symm (Sum.inl i), hx, by simpa [θSum, heq_all ⟨x, hx⟩] using hj⟩
    · rintro ⟨idx, hx, hp⟩
      refine ⟨hx, ?_⟩
      rw [isProjRootPoly_def, hhom_mul x hx,
        isProjRoot_mul_iff (isHomogeneous_homogenize P.natDegree (evalAt x P))
          (isHomogeneous_homogenize Q.natDegree (evalAt x Q))]
      rcases h : eIdx idx with i | j
      · left
        have hmem : (x, θP i ⟨x, hx⟩) ∈ zeroSetProj P S := by
          rw [hP_zero, mem_iUnion]; exact ⟨i, hx, rfl⟩
        rw [h] at hp; exact hp.symm ▸ hmem.2
      · right
        have hmem : (x, θQ j.1 ⟨x, hx⟩) ∈ zeroSetProj Q S := by
          rw [hQ_zero, mem_iUnion]; exact ⟨j.1, hx, rfl⟩
        rw [h] at hp; exact hp.symm ▸ hmem.2
  · intro idx
    rcases h : eIdx idx with i | j
    · simp only [h, θSum, multSum, Sum.elim_inl]
      by_cases hex : ∃ j : Fin kQ, ∀ x : S, θP i x = θQ j x
      · simp only [hex, ↓reduceDIte]
        exact ⟨Nat.add_pos_left (hP_mult i).1 _, fun x ↦ by
          rw [hmult_add x (θP i x), (hP_mult i).2 x, hex.choose_spec x, (hQ_mult hex.choose).2 x]⟩
      · simp only [hex, ↓reduceDIte]
        refine ⟨(hP_mult i).1, fun x ↦ ?_⟩
        have hnotQ : ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θP i x) := fun hrQ ↦ by
          obtain ⟨j, _, hj⟩ := mem_iUnion.1 (hQ_zero ▸ show (x.1, θP i x) ∈ zeroSetProj Q S from
            ⟨x.2, hrQ⟩)
          exact hex ⟨j, (hpair_dich i j).resolve_right (fun hne ↦ hne x hj)⟩
        have hmQ0 : projRootMultPoly Q.natDegree (evalAt x.1 Q) (θP i x) = 0 := by
          by_contra hpos
          exact hnotQ ((projRootMultPoly_pos_iff (natDegree_evalAt_le x.1 Q)
            (hQ_ne x.1 x.2) (θP i x)).1 (Nat.pos_of_ne_zero hpos))
        rw [hmult_add x (θP i x), (hP_mult i).2 x, hmQ0, add_zero]
    · simp only [h, θSum, multSum, Sum.elim_inr]
      refine ⟨(hQ_mult j.1).1, fun x ↦ ?_⟩
      have hnotP : ¬ IsProjRootPoly P.natDegree (evalAt x.1 P) (θQ j.1 x) := fun hrP ↦ by
        obtain ⟨i, _, hi⟩ := mem_iUnion.1 (hP_zero ▸ show (x.1, θQ j.1 x) ∈ zeroSetProj P S from
          ⟨x.2, hrP⟩)
        exact j.2 i x hi.symm
      have hmP0 : projRootMultPoly P.natDegree (evalAt x.1 P) (θQ j.1 x) = 0 := by
        by_contra hpos
        exact hnotP ((projRootMultPoly_pos_iff (natDegree_evalAt_le x.1 P)
          (hP_ne x.1 x.2) (θQ j.1 x)).1 (Nat.pos_of_ne_zero hpos))
      rw [hmult_add x (θQ j.1 x), hmP0, zero_add, (hQ_mult j.1).2 x]

/-! ### Single-Cell Construction Example and Non-Vacuity Witness -/

/-- Single-cell construction example: for $P = x_1^2 + x_2^2 - 1$ and $Q = x_1 x_2 - 1$ over
$S = (-1, 1) \subseteq \mathbb{R}$ with sample point $s = (-1/2, 0)$:
1. $S$ is a connected $1$-dimensional analytic submanifold of $\mathbb{R}$;
2. $P$ is both classically and projectively delineable on $S$, while $Q$ is projectively
   delineable on $S$ (with root section $x_1 \mapsto (1 : x_1)$) yet not classically delineable;
3. $\mathrm{Res}_{x_2}^{2, 1}(P, Q) = x_1^4 - x_1^2 + 1$ is nonzero and strictly positive
   (hence order $0$, order-invariant) on $S$;
4. `theorem_resultant_projDelineable` implies $H^1(Q)$ vanishes nowhere along the projective
   $P$-sections $\theta_1, \theta_2$, and `P * Q` is projectively delineable on $S$;
5. the sample point $(-1/2, 0)$ lies in the single cell $\{(x_1, x_2) \mid x_1 \in (-1, 1),
   -\sqrt{1 - x_1^2} < x_2 < \sqrt{1 - x_1^2}\}$, throughout which $P < 0$ and $Q < 0$. -/
theorem example_scc :
    let x₁ : MvPoly 1 := MvPolynomial.X 0
    let P : PolyMv 1 := Polynomial.X ^ 2 + Polynomial.C (x₁ ^ 2 - 1)
    let Q : PolyMv 1 := Polynomial.C x₁ * Polynomial.X - 1
    let S : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1}
    let η₁ : S → ℝ := fun x ↦ -Real.sqrt (1 - (x.1 0) ^ 2)
    let η₂ : S → ℝ := fun x ↦ Real.sqrt (1 - (x.1 0) ^ 2)
    let θ₁ : S → RP1 := fun x ↦ phi (η₁ x)
    let θ₂ : S → RP1 := fun x ↦ phi (η₂ x)
    let θQ : S → RP1 := fun x ↦
      mk ℝ ![1, x.1 0] ((vec2_ne_zero_iff 1 (x.1 0)).2 (Or.inl one_ne_zero))
    TauCeti.IsAnalyticSubmanifold 1 S ∧
      IsConnected S ∧
      (∀ x ∈ S, evalAt x P ≠ 0) ∧
      (∀ x ∈ S, evalAt x Q ≠ 0) ∧
      IsDelineable P S ∧
      IsProjDelineable P S ∧
      IsProjDelineable Q S ∧
      ¬ IsDelineable Q S ∧
      Polynomial.resultant P Q P.natDegree Q.natDegree = x₁ ^ 4 - x₁ ^ 2 + 1 ∧
      Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0 ∧
      (∀ x ∈ S, (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x = 0) ∧
      (∀ x : S, ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ₁ x) ∧
        ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ₂ x)) ∧
      (∀ x : S, θ₁ x ≠ θQ x ∧ θ₂ x ≠ θQ x) ∧
      IsProjDelineable (P * Q) S ∧
      (![(-1 / 2 : ℝ)] ∈ S ∧
        (evalAt ![(-1 / 2 : ℝ)] P).eval 0 < 0 ∧
        (evalAt ![(-1 / 2 : ℝ)] Q).eval 0 < 0 ∧
        ∀ (x : S) (y : ℝ), η₁ x < y → y < η₂ x →
          (evalAt x.1 P).eval y < 0 ∧ (evalAt x.1 Q).eval y < 0) := by
  classical
  intro x₁ P Q S η₁ η₂ θ₁ θ₂ θQ
  have hS_open : IsOpen S := isOpen_Ioo.preimage (continuous_apply (0 : Fin 1))
  have h0_mem : (![(0 : ℝ)] : Fin 1 → ℝ) ∈ S := by
    change (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1; norm_num
  have hS_sub : TauCeti.IsAnalyticSubmanifold 1 S :=
    hS_open.isAnalyticSubmanifold ⟨![0], h0_mem⟩
  have hS_img : (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' Set.Ioo (-1 : ℝ) 1 = S := by
    ext x
    exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ ht, fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩⟩
  have hS_conn : IsConnected S := by
    rw [← hS_img]
    exact (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)).image _
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id).continuousOn
  have hevP : ∀ x : Fin 1 → ℝ, evalAt x P = Polynomial.X ^ 2 + Polynomial.C ((x 0) ^ 2 - 1) :=
    fun x ↦ by simp [P, x₁]
  have hevQ : ∀ x : Fin 1 → ℝ, evalAt x Q = Polynomial.C (x 0) * Polynomial.X - 1 :=
    fun x ↦ by simp [Q, x₁]
  have hP_monic : P.Monic :=
    (Polynomial.monic_X_pow 2).add_of_left
      ((Polynomial.degree_C_le).trans_lt (by rw [Polynomial.degree_X_pow]; norm_num))
  have hP_deg : P.natDegree = 2 := by
    rw [show P = Polynomial.X ^ 2 + Polynomial.C (x₁ ^ 2 - 1) from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact Nat.zero_lt_two
  have hQ_deg : Q.natDegree = 1 := by
    rw [show Q = Polynomial.C x₁ * Polynomial.X + Polynomial.C (-1) by simp [Q, sub_eq_add_neg],
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 1)), Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul (MvPolynomial.X_ne_zero (0 : Fin 1)), Polynomial.natDegree_X,
        Polynomial.natDegree_C]; exact zero_lt_one
  have hP_lc : ∀ x ∈ S, MvPolynomial.eval x (P.coeff P.natDegree) ≠ 0 := fun x _ ↦ by
    rw [hP_deg, show P.coeff 2 = 1 from by rw [← hP_deg]; exact hP_monic.leadingCoeff]; simp
  have hP_ne : ∀ x ∈ S, evalAt x P ≠ 0 := fun x hx h0 ↦ by
    have hlc := hP_lc x hx; rw [← coeff_evalAt, h0, Polynomial.coeff_zero] at hlc; exact hlc rfl
  have hQ_ne : ∀ x ∈ S, evalAt x Q ≠ 0 := fun x _ h0 ↦ by
    have h := congrArg (Polynomial.eval 0) h0; rw [hevQ] at h; norm_num at h
  have h1_sub_pos : ∀ x : S, 0 < 1 - (x.1 0) ^ 2 := fun x ↦ by
    have hx : x.1 0 ∈ Set.Ioo (-1 : ℝ) 1 := x.2; rw [Set.mem_Ioo] at hx; nlinarith
  have hη_lt : ∀ x : S, η₁ x < η₂ x := fun x ↦ by
    have hpos : 0 < Real.sqrt (1 - (x.1 0) ^ 2) := Real.sqrt_pos.2 (h1_sub_pos x)
    dsimp only [η₁, η₂]; linarith
  have hP_fac : ∀ x : S, evalAt x.1 P =
      (Polynomial.X - Polynomial.C (η₁ x)) * (Polynomial.X - Polynomial.C (η₂ x)) := fun x ↦ by
    have hsq := Real.sq_sqrt (le_of_lt (h1_sub_pos x))
    rw [hevP]; dsimp only [η₁, η₂]
    have hC : Polynomial.C ((x.1 0) ^ 2 - 1) =
        -(Polynomial.C (Real.sqrt (1 - (x.1 0) ^ 2)) *
          Polynomial.C (Real.sqrt (1 - (x.1 0) ^ 2))) := by
      rw [← map_mul, ← sq, hsq, ← map_neg]; ring_nf
    rw [hC, map_neg]; ring
  have hη₂_cont : Continuous η₂ :=
    Real.continuous_sqrt.comp (continuous_const.sub
      (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).pow 2))
  have hP_del : IsDelineable P S := by
    let η : Fin 2 → S → ℝ := ![η₁, η₂]
    refine ⟨2, η, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact hη₂_cont.neg
      · exact hη₂_cont
    · intro i j hij x
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (hη_lt x).ne
      · exact (hη_lt x).ne'
      · exact (hij rfl).elim
    · ext ⟨x, u⟩
      simp only [mem_zeroSetReal_iff, mem_iUnion, mem_graphOn_iff, Fin.exists_fin_two]
      refine ⟨fun ⟨hx, hr⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [Polynomial.IsRoot, hP_fac ⟨x, hx⟩, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
          mul_eq_zero, sub_eq_zero, sub_eq_zero] at hr
        rcases hr with rfl | rfl
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
      · rcases h with ⟨hx, hu⟩ | ⟨hx, hu⟩
        · exact ⟨hx, by rw [hu, Polynomial.IsRoot, hP_fac ⟨x, hx⟩]; simp [η]⟩
        · exact ⟨hx, by rw [hu, Polynomial.IsRoot, hP_fac ⟨x, hx⟩]; simp [η]⟩
    · intro i
      refine ⟨zero_lt_one, fun x ↦ ?_⟩
      rw [hP_fac x, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
      fin_cases i
      · simp [η, (hη_lt x).ne]
      · simp [η, (hη_lt x).ne']
  have hP_proj : IsProjDelineable P S :=
    (isProjDelineable_iff_isDelineable_of_leadingCoeff_ne_zero hP_lc).2 hP_del
  have hQ_mult : ∀ (x : S) (p : RP1),
      projRootMultPoly Q.natDegree (evalAt x.1 Q) p = if p = θQ x then 1 else 0 := by
    intro x p
    rw [hQ_deg, hevQ]
    have hle : (Polynomial.C (x.1 0) * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
      rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simpa using Polynomial.natDegree_C_mul_X_pow_le (x.1 0) 1) (by simp))
    have hne0 : (Polynomial.C (x.1 0) * Polynomial.X - 1 : ℝ[X]) ≠ 0 := by
      simpa [hevQ] using hQ_ne x.1 x.2
    by_cases hx0 : x.1 0 = 0
    · have hθQ_inf : θQ x = infty := by simp [θQ, infty_def, hx0]
      by_cases hp : p = infty
      · subst hp; rw [hθQ_inf, ite_eq_left rfl, projRootMultPoly_infty hle hne0, hx0]; simp
      · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
        rw [hθQ_inf, ite_eq_right hp, hp_eq, projRootMultPoly_phi hle hne0, hx0, map_zero,
          zero_mul, zero_sub, ← Polynomial.C_1, ← map_neg, Polynomial.rootMultiplicity_C]
    · have hθQ_phi : θQ x = phi (x.1 0)⁻¹ := by
        rw [phi_def, mk_eq_mk_iff']
        refine ⟨x.1 0, funext fun i ↦ by fin_cases i <;> [exact mul_inv_cancel₀ hx0; simp]⟩
      have hfac : Polynomial.C (x.1 0) * Polynomial.X - 1 =
          Polynomial.C (x.1 0) * (Polynomial.X - Polynomial.C (x.1 0)⁻¹) := by
        rw [mul_sub, ← map_mul, mul_inv_cancel₀ hx0, map_one]
      by_cases hp : p = infty
      · subst hp
        rw [hθQ_phi, ite_eq_right (phi_ne_infty _).symm, projRootMultPoly_infty hle hne0, hfac,
          Polynomial.natDegree_C_mul hx0, Polynomial.natDegree_X_sub_C]
      · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
        rw [hθQ_phi, hp_eq, projRootMultPoly_phi hle hne0, hfac,
          Polynomial.rootMultiplicity_C_mul hx0, Polynomial.rootMultiplicity_X_sub_C,
          phi_injective.eq_iff]
  have hQ_proj : IsProjDelineable Q S := by
    refine ⟨1, fun _ ↦ θQ, fun _ ↦ 1, ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_,
      fun _ ↦ ⟨zero_lt_one, fun x ↦ by rw [hQ_mult x]; simp⟩⟩
    · intro _; exact Projectivization.continuous_mk
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_const
          · exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val) _
    · ext ⟨x, p⟩
      simp only [mem_zeroSetProj_iff, mem_iUnion, mem_graphOn_iff, Fin.exists_fin_one]
      refine ⟨fun ⟨hx, hr⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hp⟩ ↦ ⟨hx, ?_⟩⟩
      · have hpos := (projRootMultPoly_pos_iff (natDegree_evalAt_le x Q) (hQ_ne x hx) p).2 hr
        rw [hQ_mult ⟨x, hx⟩ p] at hpos; by_contra hne; simp [hne] at hpos
      · rw [hp]; exact (projRootMultPoly_pos_iff (natDegree_evalAt_le x Q) (hQ_ne x hx) _).1
          (by rw [hQ_mult ⟨x, hx⟩]; simp)
  have hQ_not_del : ¬ IsDelineable Q S := by
    rintro ⟨k, ξ, mult, _, _, hzero, _⟩
    have hroot2 : ((![(1 / 2 : ℝ)] : Fin 1 → ℝ), (2 : ℝ)) ∈ zeroSetReal Q S :=
      ⟨by change (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1; norm_num,
        by rw [Polynomial.IsRoot, hevQ]; norm_num⟩
    obtain ⟨i, _, _⟩ := mem_iUnion.1 (hzero ▸ hroot2)
    have hmem0 : ((![(0 : ℝ)] : Fin 1 → ℝ), ξ i ⟨![0], h0_mem⟩) ∈ zeroSetReal Q S := by
      rw [hzero, mem_iUnion]; exact ⟨i, h0_mem, rfl⟩
    have hbad := hmem0.2; rw [Polynomial.IsRoot, hevQ] at hbad; norm_num at hbad
  have hRes_eq : Polynomial.resultant P Q P.natDegree Q.natDegree = x₁ ^ 4 - x₁ ^ 2 + 1 := by
    rw [hP_deg, hQ_deg]
    refine sub_eq_zero.1 (mvPolynomial_eq_zero_of_forall_eval_eq_zero fun x ↦ ?_)
    rw [map_sub, ← Polynomial.resultant_map_map]
    change Polynomial.resultant (evalAt x P) (evalAt x Q) 2 1 -
      MvPolynomial.eval x (x₁ ^ 4 - x₁ ^ 2 + 1) = 0
    have hRval : MvPolynomial.eval x (x₁ ^ 4 - x₁ ^ 2 + 1) = (x 0) ^ 4 - (x 0) ^ 2 + 1 := by
      simp [x₁]
    rw [hRval, hevP, hevQ]
    by_cases hx0 : x 0 = 0
    · rw [hx0, show Polynomial.C (0 : ℝ) * Polynomial.X - 1 = Polynomial.C (-1 : ℝ) by simp,
        Polynomial.resultant_C_right,
        show (Polynomial.X ^ 2 + Polynomial.C ((0 : ℝ) ^ 2 - 1) : ℝ[X]).coeff 2 = 1 by
          simp [Polynomial.coeff_one]]
      norm_num
    · have hQfac : Polynomial.C (x 0) * Polynomial.X - 1 =
          Polynomial.C (x 0) * (Polynomial.X - Polynomial.C (x 0)⁻¹) := by
        rw [mul_sub, ← map_mul, mul_inv_cancel₀ hx0, map_one]
      have hP_le : (Polynomial.X ^ 2 + Polynomial.C ((x 0) ^ 2 - 1) : ℝ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) (by simp only [Polynomial.natDegree_C]; omega))
      rw [hQfac, Polynomial.resultant_C_mul_right, Polynomial.resultant_X_sub_C_right _ _ _ hP_le]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hx0]; ring
  have hRes_pos : ∀ x : Fin 1 → ℝ,
      0 < MvPolynomial.eval x (Polynomial.resultant P Q P.natDegree Q.natDegree) := fun x ↦ by
    rw [hRes_eq, show MvPolynomial.eval x (x₁ ^ 4 - x₁ ^ 2 + 1) = (x 0) ^ 4 - (x 0) ^ 2 + 1 by
      simp [x₁]]
    nlinarith [sq_nonneg ((x 0) ^ 2 - 1 / 2)]
  have hRes_ne : Polynomial.resultant P Q P.natDegree Q.natDegree ≠ 0 := fun h0 ↦ by
    have h := hRes_pos ![0]; rw [h0, map_zero] at h; exact lt_irrefl 0 h
  have hRes_ord : ∀ x ∈ S,
      (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x = 0 := fun x _ ↦
    MvPolynomial.orderAt_eq_zero_iff.2 (hRes_pos x).ne'
  have hRes_ord_inv : ∀ x ∈ S, ∀ y ∈ S,
      (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt x =
        (Polynomial.resultant P Q P.natDegree Q.natDegree).orderAt y := fun x hx y hy ↦ by
    rw [hRes_ord x hx, hRes_ord y hy]
  obtain ⟨k, θ, mult, _, _, hθ_zero, _, hθ_dich⟩ :=
    theorem_resultant_projDelineable hS_sub hS_conn.isPreconnected hP_proj hRes_ne hRes_ord_inv
  have hθ_none : ∀ i : Fin k, ∀ x : S, ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ i x) := by
    intro i
    refine (hθ_dich i).resolve_left fun hall ↦ ?_
    have hmemP : (![(0 : ℝ)], θ i ⟨![0], h0_mem⟩) ∈ zeroSetProj P S := by
      rw [hθ_zero, mem_iUnion]; exact ⟨i, h0_mem, rfl⟩
    have hposQ := (projRootMultPoly_pos_iff (natDegree_evalAt_le ![0] Q)
      (hQ_ne ![0] h0_mem) _).2 (hall ⟨![0], h0_mem⟩)
    rw [hQ_mult ⟨![0], h0_mem⟩] at hposQ
    have hp_inf : θ i ⟨![0], h0_mem⟩ = infty := by
      have h1 : θ i ⟨![0], h0_mem⟩ = θQ ⟨![0], h0_mem⟩ := by
        by_contra hne; simp [hne] at hposQ
      simpa [θQ, infty_def] using h1
    have hrP := hmemP.2
    rw [hp_inf, isProjRootPoly_infty_iff (natDegree_evalAt_le ![0] P), coeff_evalAt] at hrP
    exact hP_lc ![0] h0_mem hrP
  have hno_van : ∀ x : S,
      ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ₁ x) ∧
        ¬ IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θ₂ x) := by
    intro x
    have h1 : (x.1, θ₁ x) ∈ zeroSetProj P S := by
      rw [phi_mem_zeroSetProj_iff, mem_zeroSetReal_iff]
      exact ⟨x.2, by rw [Polynomial.IsRoot, hP_fac x]; simp⟩
    have h2 : (x.1, θ₂ x) ∈ zeroSetProj P S := by
      rw [phi_mem_zeroSetProj_iff, mem_zeroSetReal_iff]
      exact ⟨x.2, by rw [Polynomial.IsRoot, hP_fac x]; simp⟩
    obtain ⟨i₁, _, hi₁⟩ := mem_iUnion.1 (hθ_zero ▸ h1)
    obtain ⟨i₂, _, hi₂⟩ := mem_iUnion.1 (hθ_zero ▸ h2)
    dsimp only at hi₁ hi₂
    rw [hi₁, hi₂]
    exact ⟨hθ_none i₁ x, hθ_none i₂ x⟩
  have hθ_disj : ∀ x : S, θ₁ x ≠ θQ x ∧ θ₂ x ≠ θQ x := fun x ↦ by
    have hQ_root : IsProjRootPoly Q.natDegree (evalAt x.1 Q) (θQ x) :=
      (projRootMultPoly_pos_iff (natDegree_evalAt_le x.1 Q) (hQ_ne x.1 x.2) _).1
        (by rw [hQ_mult x]; simp)
    exact ⟨fun h ↦ (hno_van x).1 (h ▸ hQ_root), fun h ↦ (hno_van x).2 (h ▸ hQ_root)⟩
  have hPQ_proj : IsProjDelineable (P * Q) S :=
    isProjDelineable_mul_of_resultant_orderInvariant hS_sub hS_conn.isPreconnected
      hP_proj hQ_proj hRes_ne hRes_ord_inv
  have hcell : ∀ (x : S) (y : ℝ), η₁ x < y → y < η₂ x →
      (evalAt x.1 P).eval y < 0 ∧ (evalAt x.1 Q).eval y < 0 := by
    intro x y hy₁ hy₂
    have hsq := Real.sq_sqrt (le_of_lt (h1_sub_pos x))
    have hy_sq : y ^ 2 < 1 - (x.1 0) ^ 2 := by
      dsimp only [η₁, η₂] at hy₁ hy₂; nlinarith [sq_nonneg y, hsq]
    rw [hevP, hevQ]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    exact ⟨by linarith, by nlinarith [sq_nonneg (x.1 0 - y)]⟩
  exact ⟨hS_sub, hS_conn, hP_ne, hQ_ne, hP_del, hP_proj, hQ_proj, hQ_not_del, hRes_eq, hRes_ne,
    hRes_ord, hno_van, hθ_disj, hPQ_proj,
    by change (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1; norm_num,
    by rw [hevP]; norm_num, by rw [hevQ]; norm_num, hcell⟩

end Papers.arxiv_2411_13300
