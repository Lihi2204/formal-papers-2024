module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_04779.Basic

import PaperLib.Dynamics.SymbolicDynamics.Subshift
import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Topological Stability, Shadowing, and Non-Sufficiency of a Single Right Inverse

Formalization of the topological-stability-to-shadowing implication and single-right-inverse
counterexamples in $\mathbb{Z}_p$ and $\mathbb{Q}_p$:
1. Infinite ball images of nowhere locally constant continuous maps, proper approximations of
   $\delta$-pseudo-orbits, and counterexamples to the strict jump bound in the source preprint.
2. Finite proper-sequence translation via small-displacement homeomorphisms on ultrametric groups.
3. Topological stability + nowhere local constancy implies shadowing on proper ultrametric groups
   (and for uniformly continuous maps on $\mathbb{Z}_p$ and $\mathbb{Q}_p$).
4. Continuous maps on $\mathbb{Z}_p$ and $\mathbb{Q}_p$ (all primes $p \ge 2$) with a contractive
   right inverse failing shadowing, Lipschitz structural stability, and topological stability, plus
   a counterexample for the non-contractive $\tilde{R}_a$ formula in the source proof.

## Main declarations

- `Dynamics.PadicNonInvertible.infinite_image_ball_of_isNowhereLocallyConstant`
- `Dynamics.PadicNonInvertible.exists_proper_approx_pseudoOrbit`,
  `Dynamics.PadicNonInvertible.exists_proper_approx_pseudoOrbit_padicInt`,
  `Dynamics.PadicNonInvertible.exists_proper_approx_pseudoOrbit_padic`
- `Dynamics.PadicNonInvertible.not_strict_bound_lemma_local_images_padicInt`,
  `Dynamics.PadicNonInvertible.not_strict_bound_lemma_local_images_padic`
- `Dynamics.PadicNonInvertible.exists_homeomorph_translate_proper`,
  `Dynamics.PadicNonInvertible.exists_homeomorph_translate_proper_padicInt`,
  `Dynamics.PadicNonInvertible.exists_homeomorph_translate_proper_padic`
- General theorem: `hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant`
- `Dynamics.PadicNonInvertible.proposition_topological_stability_implies_shadowing_padicInt`,
  `Dynamics.PadicNonInvertible.proposition_topological_stability_implies_shadowing_padic`
- `Dynamics.PadicNonInvertible.exists_rightInverse_contraction_not_shadowing_not_stable_padicInt`,
  `Dynamics.PadicNonInvertible.exists_rightInverse_contraction_not_shadowing_not_stable_padic`
- `Dynamics.PadicNonInvertible.paper_tildeR_not_contraction_padic`

## Source correspondence

- `arXiv:2408.04779`: `\label{Lem3_Local Images of Continuous s}`, and
  `\label{Theor1_Single Right Inverse does not suffice for shadowing}`.

## Formalization Notes

1. In `\label{Lem3_Local Images of Continuous s}`, $\|z_{n+1} - f(z_n)\|_p < \max\{\delta, \rho\}$
   fails when $\|f(x_n) - x_{n+1}\|_p = \delta$ and $\rho < \delta$
   (`not_strict_bound_lemma_local_images_padicInt`,
   `not_strict_bound_lemma_local_images_padic`); repaired to $\le \max\{\delta, \rho\}$.
2. In `\label{Theor1_Single Right Inverse does not suffice for shadowing}` for $\mathbb{Q}_p$,
   $\tilde{R}_a(x) = a p^{u_p(x)} + p^2 x$ ($u_p(x) \le -1$) is not a contraction
   (`paper_tildeR_not_contraction_padic`); proved via $\{x\}_p$ and $\lfloor x \rfloor_p$.
-/

public section

open Filter Set Topology
open scoped TopologicalSpace

namespace Dynamics.PadicNonInvertible

/-! ### Local images and proper approximation of pseudo-orbits -/

section LocalImagesAndProperApprox

/-- If $f : X \to X$ is continuous and nowhere locally constant on a normed additive group $X$,
then every open ball $B(x, \delta)$ with $\delta > 0$ has an infinite image under $f$. -/
theorem infinite_image_ball_of_isNowhereLocallyConstant {X : Type*} [NormedAddCommGroup X]
    {f : X → X} (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f) (x : X)
    {δ : ℝ} (hδ : 0 < δ) : (f '' Metric.ball x δ).Infinite := by
  intro hfin
  have hopen : IsOpen (Metric.ball x δ ∩ (f ⁻¹' ((f '' Metric.ball x δ) \ {f x}))ᶜ) :=
    Metric.isOpen_ball.inter ((Set.Finite.sdiff hfin).isClosed.preimage hf_cont).isOpen_compl
  obtain ⟨ε, hε, hsub⟩ :=
    Metric.isOpen_iff.mp hopen x ⟨Metric.mem_ball_self hδ, fun hxS ↦ hxS.2 rfl⟩
  refine isNowhereLocallyConstant_iff.mp hf_nlc x (isLocallyConstantAt_iff.mpr ⟨ε, hε, f x, ?_⟩)
  intro z hz; have hzb := hsub hz; by_contra hne; exact hzb.2 ⟨mem_image_of_mem f hzb.1, hne⟩

private lemma exists_approx_avoiding {X : Type*} [NormedAddCommGroup X] {f : X → X}
    (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f) {s : Set X} (hs : s.Finite)
    (u : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ v : X, ‖u - v‖ < ρ ∧ ‖f u - f v‖ < ρ ∧ f v ∉ s := by
  obtain ⟨η₀, hη₀, hcont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt ρ hρ
  obtain ⟨_, ⟨v, hv_ball, rfl⟩, hvS⟩ :=
    ((infinite_image_ball_of_isNowhereLocallyConstant hf_cont hf_nlc u (lt_min hη₀ hρ)).sdiff
      hs).nonempty
  refine ⟨v, ?_, ?_, hvS⟩
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hv_ball).trans_le (min_le_right _ _)
  · rw [← dist_eq_norm, dist_comm]
    exact hcont ((Metric.mem_ball.mp hv_ball).trans_le (min_le_left _ _))

private noncomputable def existsProperPrefixApprox {X : Type*} [NormedAddCommGroup X] {f : X → X}
    (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f) {ρ : ℝ} (hρ : 0 < ρ)
    (x : ℕ → X) : ∀ n : ℕ, { t : Fin (n + 1) → X // Function.Injective (fun i ↦ f (t i)) ∧
      (∀ i, ‖x i.1 - t i‖ < ρ ∧ ‖f (x i.1) - f (t i)‖ < ρ) }
  | 0 =>
    let v := (exists_approx_avoiding hf_cont hf_nlc Set.finite_empty (x 0) hρ).choose
    have hv : ‖x 0 - v‖ < ρ ∧ ‖f (x 0) - f v‖ < ρ ∧ f v ∉ (∅ : Set X) :=
      (exists_approx_avoiding hf_cont hf_nlc Set.finite_empty (x 0) hρ).choose_spec
    ⟨fun _ ↦ v, fun _ _ _ ↦ Fin.ext (by omega),
      fun i ↦ by simpa [Fin.eq_zero i] using ⟨hv.1, hv.2.1⟩⟩
  | n + 1 =>
    let ih := existsProperPrefixApprox hf_cont hf_nlc hρ x n
    let w := (exists_approx_avoiding hf_cont hf_nlc
      (Set.finite_range (fun i : Fin (n + 1) ↦ f (ih.1 i))) (x (n + 1)) hρ).choose
    have hw : ‖x (n + 1) - w‖ < ρ ∧ ‖f (x (n + 1)) - f w‖ < ρ ∧
        f w ∉ Set.range (fun i : Fin (n + 1) ↦ f (ih.1 i)) :=
      (exists_approx_avoiding hf_cont hf_nlc
        (Set.finite_range (fun i : Fin (n + 1) ↦ f (ih.1 i))) (x (n + 1)) hρ).choose_spec
    ⟨Fin.snoc (α := fun _ ↦ X) ih.1 w,
      fun i j hij ↦ by
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact False.elim (hw.2.2 ⟨j, hij.symm⟩)
        | cast i =>
          induction j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact False.elim (hw.2.2 ⟨i, hij⟩)
          | cast j =>
            simp only [Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (ih.2.1 hij),
      fun i ↦ by
        induction i using Fin.lastCases with
        | last => simpa using ⟨hw.1, hw.2.1⟩
        | cast i => simpa using ih.2.2 i⟩

/-- Every $\delta$-pseudo-orbit $(x_n)$ of a continuous nowhere locally constant self-map $f$ on an
ultrametric normed additive group admits, for any $\rho > 0$, a proper approximation $(z_n)$ whose
$f$-images are proper, $\|x_n - z_n\| < \rho$, and $\|z_{n+1} - f(z_n)\| \le \max\{\delta, \rho\}$
for all $n$. -/
theorem exists_proper_approx_pseudoOrbit {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    {f : X → X} (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f)
    {δ ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → X} (hx : IsPseudoOrbit f δ x) :
    ∃ z : ℕ → X, Function.Injective z ∧ Function.Injective (fun n ↦ f (z n)) ∧
      (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ ≤ max δ ρ := by
  let seq := existsProperPrefixApprox hf_cont hf_nlc hρ0 x
  have hcompat : ∀ (m k : ℕ) (hm : m ≤ k),
      (seq k).1 ⟨m, Nat.lt_succ_of_le hm⟩ = (seq m).1 (Fin.last m) := fun m k hm ↦ by
    induction k with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hm; rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · change (existsProperPrefixApprox hf_cont hf_nlc hρ0 x (k + 1)).1
          (Fin.castSucc ⟨m, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp hlt)⟩) = _
        dsimp only [existsProperPrefixApprox]; rw [Fin.snoc_castSucc]
        exact ih (Nat.lt_succ_iff.mp hlt)
  let z : ℕ → X := fun n ↦ (seq n).1 (Fin.last n)
  have hfz_inj : Function.Injective (fun n ↦ f (z n)) := by
    have hle : ∀ m n : ℕ, m ≤ n → f (z m) = f (z n) → m = n := fun m n hle hmn ↦
      congrArg Fin.val ((seq n).2.1 (by
        change f ((seq n).1 ⟨m, Nat.lt_succ_of_le hle⟩) = f ((seq n).1 ⟨n, Nat.lt_succ_self n⟩)
        rw [hcompat m n hle]; exact hmn))
    intro m n hmn; rcases le_total m n with h | h
    · exact hle m n h hmn
    · exact (hle n m h hmn.symm).symm
  have hclose : ∀ n, ‖x n - z n‖ < ρ ∧ ‖f (x n) - f (z n)‖ < ρ := fun n ↦ by
    simpa [z] using (seq n).2.2 (Fin.last n)
  refine ⟨z, fun m n hmn ↦ hfz_inj (congrArg f hmn), hfz_inj, fun n ↦ (hclose n).1, fun n ↦ ?_⟩
  rw [show z (n + 1) - f (z n) =
      (z (n + 1) - x (n + 1)) + ((x (n + 1) - f (x n)) + (f (x n) - f (z n))) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (by rw [norm_sub_rev]; exact (hclose (n + 1)).1.le.trans (le_max_right _ _))
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (by rw [norm_sub_rev]; exact (isPseudoOrbit_iff.mp hx n).trans (le_max_left _ _))
      ((hclose n).2.le.trans (le_max_right _ _)))))

/-- Specialization of `exists_proper_approx_pseudoOrbit` to $\mathbb{Z}_p$. -/
theorem exists_proper_approx_pseudoOrbit_padicInt {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] → ℤ_[p]} (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f)
    {δ ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → ℤ_[p]} (hx : IsPseudoOrbit f δ x) :
    ∃ z : ℕ → ℤ_[p], Function.Injective z ∧ Function.Injective (fun n ↦ f (z n)) ∧
      (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ ≤ max δ ρ :=
  exists_proper_approx_pseudoOrbit hf_cont hf_nlc hρ0 hx

/-- Specialization of `exists_proper_approx_pseudoOrbit` to $\mathbb{Q}_p$. -/
theorem exists_proper_approx_pseudoOrbit_padic {p : ℕ} [Fact p.Prime]
    {f : ℚ_[p] → ℚ_[p]} (hf_cont : Continuous f) (hf_nlc : IsNowhereLocallyConstant f)
    {δ ρ : ℝ} (hρ0 : 0 < ρ) {x : ℕ → ℚ_[p]} (hx : IsPseudoOrbit f δ x) :
    ∃ z : ℕ → ℚ_[p], Function.Injective z ∧ Function.Injective (fun n ↦ f (z n)) ∧
      (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ ≤ max δ ρ :=
  exists_proper_approx_pseudoOrbit hf_cont hf_nlc hρ0 hx

private lemma not_strict_bound_aux {X : Type*} [NormedRing X] [IsUltrametricDist X]
    (h1 : ‖(1 : X)‖ = 1) (hsmall : ∀ ε > 0, ∃ y : X, y ≠ 0 ∧ ‖y‖ < ε) :
    ∃ (f : X → X) (δ ρ : ℝ) (x : ℕ → X),
      Continuous f ∧ IsNowhereLocallyConstant f ∧ 0 < δ ∧ 0 < ρ ∧ ρ < δ ∧
        IsPseudoOrbit f δ x ∧
        ¬ ∃ z : ℕ → X, (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ < max δ ρ := by
  let x : ℕ → X := fun n ↦ if n = 0 then 0 else 1
  refine ⟨id, 1, 1 / 2, x, continuous_id, ?_, zero_lt_one, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [isNowhereLocallyConstant_iff, isLocallyConstantAt_iff]
    rintro u ⟨ε, hε, c, hc⟩; obtain ⟨y, hy0, hyε⟩ := hsmall ε hε
    exact hy0 (add_eq_left.mp ((hc _ (by simpa [Metric.mem_ball, dist_eq_norm] using hyε)).trans
      (hc _ (Metric.mem_ball_self hε)).symm))
  · rw [isPseudoOrbit_iff]; intro n; rcases n with _ | n <;> simp [x, h1]
  · rintro ⟨z, hz_close, hz_jump⟩
    have h0 : ‖z 0‖ < 1 / 2 := by simpa [x, norm_neg] using hz_close 0
    have h1' : ‖z 1 - 1‖ < 1 / 2 := by rw [norm_sub_rev]; simpa [x] using hz_close 1
    have hle : ‖(z 1 - 1) - z 0‖ ≤ max ‖z 1 - 1‖ ‖z 0‖ := by
      simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max (z 1 - 1) (-z 0)
    have hlt1 : ‖(z 1 - 1) - z 0‖ < 1 :=
      hle.trans_lt (max_lt (h1'.trans (by norm_num)) (h0.trans (by norm_num)))
    have heq : ‖z 1 - z 0‖ = 1 := by
      rw [show z 1 - z 0 = 1 + ((z 1 - 1) - z 0) by abel,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hlt1.ne'), h1,
        max_eq_left hlt1.le]
    have hlt := hz_jump 0; norm_num [heq] at hlt

/-- Counterexample on $\mathbb{Z}_p$ showing $\|z_{n+1} - f(z_n)\|_p < \max\{\delta, \rho\}$ fails
for $f = \mathrm{id}$, $\delta = 1$, $\rho = 1/2$, and $x_0 = 0$, $x_n = 1$ ($n \ge 1$). -/
theorem not_strict_bound_lemma_local_images_padicInt {p : ℕ} [hp : Fact p.Prime] :
    ∃ (f : ℤ_[p] → ℤ_[p]) (δ ρ : ℝ) (x : ℕ → ℤ_[p]),
      Continuous f ∧ IsNowhereLocallyConstant f ∧ 0 < δ ∧ 0 < ρ ∧ ρ < δ ∧
        IsPseudoOrbit f δ x ∧
        ¬ ∃ z : ℕ → ℤ_[p], (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ < max δ ρ :=
  not_strict_bound_aux norm_one fun _ hε ↦
    let ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    ⟨(p : ℤ_[p]) ^ k, pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero), by
      simpa [norm_pow, PadicInt.norm_p, zpow_neg, zpow_natCast] using hk⟩

/-- Counterexample on $\mathbb{Q}_p$ showing $\|z_{n+1} - f(z_n)\|_p < \max\{\delta, \rho\}$ fails
for $f = \mathrm{id}$, $\delta = 1$, $\rho = 1/2$, and $x_0 = 0$, $x_n = 1$ ($n \ge 1$). -/
theorem not_strict_bound_lemma_local_images_padic {p : ℕ} [hp : Fact p.Prime] :
    ∃ (f : ℚ_[p] → ℚ_[p]) (δ ρ : ℝ) (x : ℕ → ℚ_[p]),
      Continuous f ∧ IsNowhereLocallyConstant f ∧ 0 < δ ∧ 0 < ρ ∧ ρ < δ ∧
        IsPseudoOrbit f δ x ∧
        ¬ ∃ z : ℕ → ℚ_[p], (∀ n, ‖x n - z n‖ < ρ) ∧ ∀ n, ‖z (n + 1) - f (z n)‖ < max δ ρ :=
  not_strict_bound_aux norm_one fun _ hε ↦
    let ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    ⟨(p : ℚ_[p]) ^ k, pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero), by
      simpa [norm_pow, Padic.norm_p, zpow_neg, zpow_natCast] using hk⟩

end LocalImagesAndProperApprox

/-! ### Finite proper-sequence translation via small-displacement homeomorphisms -/

section ContinuedTranslation

private lemma exists_perm_ball_preserving_aux {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {δ : ℝ} (hδ : 0 < δ) :
    ∀ (m : ℕ) (y z : Fin m → X), Function.Injective y → Function.Injective z →
      (∀ n, ‖z n - y n‖ < δ) → ∃ π : Equiv.Perm X,
        (∀ x, (∀ n, x ≠ y n) → (∀ n, x ≠ z n) → π x = x) ∧
        (∀ x, ‖π x - x‖ < δ) ∧ ∀ n, π (y n) = z n
  | 0, _, _, _, _, _ => ⟨1, fun _ _ _ ↦ rfl, fun _ ↦ by simpa using hδ, fun n ↦ n.elim0⟩
  | m + 1, y, z, hy, hz, hzy => by
    classical
    obtain ⟨π₀, hπ₀_out, hπ₀_bd, hπ₀_map⟩ := exists_perm_ball_preserving_aux hδ m
      (y ∘ Fin.castSucc) (z ∘ Fin.castSucc) (hy.comp (Fin.castSucc_injective m))
      (hz.comp (Fin.castSucc_injective m)) (fun n ↦ hzy n.castSucc)
    let a := π₀ (y (Fin.last m)); let b := z (Fin.last m)
    refine ⟨Equiv.swap a b * π₀, fun x hny hnz ↦ ?_, fun x ↦ ?_, fun n ↦ ?_⟩
    · have hfix : π₀ x = x := hπ₀_out x (fun i ↦ hny i.castSucc) (fun i ↦ hnz i.castSucc)
      change Equiv.swap a b (π₀ x) = x; rw [hfix, Equiv.swap_apply_of_ne_of_ne
        (fun hxa ↦ hny (Fin.last m) (π₀.injective (hfix.trans hxa))) (hnz (Fin.last m))]
    · change ‖Equiv.swap a b (π₀ x) - x‖ < δ
      by_cases hxa : π₀ x = a
      · rw [hxa, Equiv.swap_apply_left, show x = y (Fin.last m) from π₀.injective hxa]
        exact hzy (Fin.last m)
      · by_cases hxb : π₀ x = b
        · rw [hxb, Equiv.swap_apply_right, show a - x = (a - y (Fin.last m)) +
            ((y (Fin.last m) - b) + (π₀ x - x)) by rw [hxb]; abel]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπ₀_bd _)
            ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
              (by rw [norm_sub_rev]; exact hzy (Fin.last m)) (hπ₀_bd x))))
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact hπ₀_bd x
    · change Equiv.swap a b (π₀ (y n)) = z n; induction n using Fin.lastCases with
      | last => exact Equiv.swap_apply_left a b
      | cast i =>
        have hi : π₀ (y i.castSucc) = z i.castSucc := hπ₀_map i
        rw [hi, Equiv.swap_apply_of_ne_of_ne
          (fun hza ↦ Fin.castSucc_ne_last i (hy (π₀.injective (hi.trans hza))))
          (fun hzb ↦ Fin.castSucc_ne_last i (hz hzb))]

private lemma exists_disjoint_radius {X : Type*} [NormedAddCommGroup X] {δ : ℝ} (hδ : 0 < δ)
    (S : Finset X) : ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < ‖a - b‖ := by
  classical
  let D : Finset ℝ := S.offDiag.image (fun p ↦ ‖p.1 - p.2‖)
  rcases D.eq_empty_or_nonempty with hD | hD
  · refine ⟨δ / 2, half_pos hδ, half_lt_self hδ, fun a ha b hb hab ↦ ?_⟩
    have hm : ‖a - b‖ ∈ D :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩
    simp [hD] at hm
  · have hm_pos : 0 < D.min' hD := by
      rw [Finset.lt_min'_iff]; intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    refine ⟨min δ (D.min' hD) / 2, half_pos (lt_min hδ hm_pos),
      (half_lt_self (lt_min hδ hm_pos)).trans_le (min_le_left _ _), fun a ha b hb hab ↦ ?_⟩
    exact (half_lt_self (lt_min hδ hm_pos)).trans_le ((min_le_right _ _).trans (Finset.min'_le D _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)))

private lemma continuous_of_eqOn_closedBall_and_compl {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {S : Finset X} {r : ℝ} (hr : 0 < r) (σ : X → X) (φ : X → X)
    (hon : ∀ a ∈ S, ∀ x ∈ Metric.closedBall a r, φ x = x - a + σ a)
    (hoff : ∀ x, (∀ a ∈ S, x ∉ Metric.closedBall a r) → φ x = x) : Continuous φ := by
  rw [continuous_iff_continuousAt]; intro x₀
  by_cases h : ∃ a ∈ S, x₀ ∈ Metric.closedBall a r
  · obtain ⟨a, ha, hx₀⟩ := h
    exact (((continuous_id.sub continuous_const).add continuous_const).continuousAt).congr
      (EventuallyEq.symm (Filter.eventually_of_mem ((IsUltrametricDist.isOpen_closedBall a
        hr.ne').mem_nhds hx₀) (hon a ha)))
  · have hclosed : IsClosed (⋃ a ∈ S, Metric.closedBall a r) :=
      S.finite_toSet.isClosed_biUnion fun a _ ↦ Metric.isClosed_closedBall
    exact continuousAt_id.congr (EventuallyEq.symm (Filter.eventually_of_mem
      (hclosed.isOpen_compl.mem_nhds (by simpa using h)) fun x hx ↦ hoff x (by simpa using hx)))

/-- Given $\delta > 0$ and proper finite sequences $(z_n)_{n=0}^k$ and $(y_n)_{n=0}^k$ in an
ultrametric normed additive group $X$ with $\|z_n - y_n\| < \delta$ for all $n$, there exists a
homeomorphism $\varphi : X \simeq_t X$ with $\sup_x \|\varphi(x) - x\| < 3\delta$ and
$\varphi(y_n) = z_n$ for all $0 \le n \le k$. -/
theorem exists_homeomorph_translate_proper {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {z y : Fin (k + 1) → X}
    (hz : Function.Injective z) (hy : Function.Injective y) (hzy : ∀ n, ‖z n - y n‖ < δ) :
    ∃ φ : X ≃ₜ X, (∃ C < 3 * δ, ∀ x, ‖φ x - x‖ ≤ C) ∧ ∀ n, φ (y n) = z n := by
  classical
  let S : Finset X := Finset.univ.image y ∪ Finset.univ.image z
  obtain ⟨π, hπ_out, hπ_close, hπ_map⟩ :=
    exists_perm_ball_preserving_aux hδ (k + 1) y z hy hz hzy
  have hπ_mem : ∀ a, a ∈ S ↔ π a ∈ S := by
    have hnotS : ∀ x, x ∉ S → π x = x := fun x hxS ↦ hπ_out x
      (fun n h ↦ hxS (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem y (Finset.mem_univ n))))
      (fun n h ↦ hxS (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem z (Finset.mem_univ n))))
    intro a; exact ⟨fun ha ↦ by by_contra hna; exact hna (π.injective (hnotS (π a) hna).symm ▸ ha),
      fun hpa ↦ by by_contra hna; rw [hnotS a hna] at hpa; exact hna hpa⟩
  obtain ⟨r, hr, _, hdisj⟩ := exists_disjoint_radius hδ S
  let mkFun : (X → X) → (X → X) := fun σ x ↦
    if h : ∃ a ∈ S, x ∈ Metric.closedBall a r then x - h.choose + σ h.choose else x
  have hmk_on : ∀ σ a, a ∈ S → ∀ x ∈ Metric.closedBall a r, mkFun σ x = x - a + σ a := by
    intro σ a ha x hx; have hex : ∃ b ∈ S, x ∈ Metric.closedBall b r := ⟨a, ha, hx⟩
    dsimp only [mkFun]; rw [dite_eq_left hex]
    have hch : hex.choose = a := by
      by_contra hne
      have h1 : ‖hex.choose - x‖ ≤ r := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_closedBall.mp hex.choose_spec.2
      exact (hdisj hex.choose hex.choose_spec.1 a ha hne).not_ge
        (by rw [show hex.choose - a = (hex.choose - x) + (x - a) by abel]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le h1 (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx)))
    rw [hch]
  have hmk_off : ∀ σ x, (∀ a ∈ S, x ∉ Metric.closedBall a r) → mkFun σ x = x := fun σ x hx ↦ by
    dsimp only [mkFun]; rw [dite_eq_right (by simpa using hx)]
  have hmk_inv : ∀ (σ : Equiv.Perm X), (∀ a, a ∈ S ↔ σ a ∈ S) →
      Function.LeftInverse (mkFun σ.symm) (mkFun σ) := fun σ hmem x ↦ by
    by_cases hx : ∃ a ∈ S, x ∈ Metric.closedBall a r
    · obtain ⟨a, ha, hxa⟩ := hx; have hfx := hmk_on σ a ha x hxa
      have hmem' : mkFun σ x ∈ Metric.closedBall (σ a) r := by
        rw [hfx, Metric.mem_closedBall, dist_eq_norm, show x - a + σ a - σ a = x - a by abel]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hxa
      rw [hmk_on σ.symm (σ a) ((hmem a).mp ha) (mkFun σ x) hmem', hfx]
      simp only [Equiv.symm_apply_apply]; abel
    · rw [hmk_off σ x (by simpa using hx), hmk_off σ.symm x (by simpa using hx)]
  let φ : X ≃ₜ X := ⟨⟨mkFun π, mkFun π.symm, hmk_inv π hπ_mem,
      hmk_inv π.symm (fun a ↦ by simpa using (hπ_mem (π.symm a)).symm)⟩,
    continuous_of_eqOn_closedBall_and_compl hr π (mkFun π) (hmk_on π) (hmk_off π),
    continuous_of_eqOn_closedBall_and_compl hr π.symm (mkFun π.symm)
      (hmk_on π.symm) (hmk_off π.symm)⟩
  have hS_ne : S.Nonempty :=
    ⟨y 0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let C : ℝ := S.sup' hS_ne (fun a ↦ ‖π a - a‖)
  refine ⟨φ, ⟨C, ((Finset.sup'_lt_iff hS_ne).mpr fun a _ ↦ hπ_close a).trans (by linarith),
    fun x ↦ ?_⟩, fun n ↦ ?_⟩
  · change ‖mkFun π x - x‖ ≤ C
    by_cases hx : ∃ a ∈ S, x ∈ Metric.closedBall a r
    · obtain ⟨a, ha, hxa⟩ := hx
      rw [hmk_on π a ha x hxa, show x - a + π a - x = π a - a by abel]
      exact Finset.le_sup' (fun a ↦ ‖π a - a‖) ha
    · rw [hmk_off π x (by simpa using hx), sub_self, norm_zero]
      exact (norm_nonneg _).trans (Finset.le_sup' (fun a ↦ ‖π a - a‖) hS_ne.choose_spec)
  · have hyn : y n ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    change mkFun π (y n) = z n
    rw [hmk_on π (y n) hyn (y n) (Metric.mem_closedBall_self hr.le), sub_self, zero_add, hπ_map n]

/-- Specialization of `exists_homeomorph_translate_proper` to $\mathbb{Z}_p$. -/
theorem exists_homeomorph_translate_proper_padicInt {p : ℕ} [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) {z y : Fin (k + 1) → ℤ_[p]} (hz : Function.Injective z) (hy : Function.Injective y)
    (hzy : ∀ n, ‖z n - y n‖ < δ) :
    ∃ φ : ℤ_[p] ≃ₜ ℤ_[p], (∃ C < 3 * δ, ∀ x, ‖φ x - x‖ ≤ C) ∧ ∀ n, φ (y n) = z n :=
  exists_homeomorph_translate_proper hδ k hz hy hzy

/-- Specialization of `exists_homeomorph_translate_proper` to $\mathbb{Q}_p$. -/
theorem exists_homeomorph_translate_proper_padic {p : ℕ} [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) {z y : Fin (k + 1) → ℚ_[p]} (hz : Function.Injective z) (hy : Function.Injective y)
    (hzy : ∀ n, ‖z n - y n‖ < δ) :
    ∃ φ : ℚ_[p] ≃ₜ ℚ_[p], (∃ C < 3 * δ, ∀ x, ‖φ x - x‖ ≤ C) ∧ ∀ n, φ (y n) = z n :=
  exists_homeomorph_translate_proper hδ k hz hy hzy

end ContinuedTranslation

/-! ### Topological stability implies shadowing -/

section TopologicalStabilityToShadowing

/-- A continuous, topologically stable, nowhere locally constant self-map of a proper ultrametric
normed additive group has the shadowing property. -/
theorem hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant
    {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] [ProperSpace X]
    {f : X → X} (hf_cont : Continuous f) (hf_ts : IsTopologicallyStable f)
    (hf_nlc : IsNowhereLocallyConstant f) : HasShadowing f := by
  rw [hasShadowing_iff]; intro ε hε
  obtain ⟨η, hη, hstab⟩ := isTopologicallyStable_iff.mp hf_ts (ε / 2) (half_pos hε)
  let δ₁ : ℝ := η / 3; have hδ₁ : 0 < δ₁ := div_pos hη (by norm_num)
  let δ : ℝ := δ₁ / 2; have hδ : 0 < δ := half_pos hδ₁
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  let ρ : ℝ := min (δ / 2) (ε / 2)
  have hρ0 : 0 < ρ := lt_min (half_pos hδ) (half_pos hε)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hρε : ρ ≤ ε / 2 := min_le_right _ _
  obtain ⟨z, hz_inj, hfz_inj, hz_close, hz_jump⟩ :=
    exists_proper_approx_pseudoOrbit hf_cont hf_nlc hρ0 hx
  have hstep : ∀ k : ℕ, ∃ w : X,
      w ∈ Metric.closedBall (z 0) (ε / 2) ∧ ∀ m ≤ k + 1, ‖z m - f^[m] w‖ ≤ ε / 2 := fun k ↦ by
    obtain ⟨φ, ⟨C, hC_lt, hφ_bound⟩, hφ_map⟩ := exists_homeomorph_translate_proper hδ₁ k
      (fun a b hab ↦ Fin.ext (Nat.succ.inj (hz_inj hab)))
      (fun a b hab ↦ Fin.ext (hfz_inj hab))
      (fun n ↦ ((hz_jump n.1).trans_eq (max_eq_left hρδ.le)).trans_lt (half_lt_self hδ₁))
    obtain ⟨h, _, hh_bound, hh_conj⟩ := hstab (φ ∘ f) (φ.continuous.comp hf_cont) fun u ↦ by
      rw [norm_sub_rev]; exact (hφ_bound (f u)).trans (hC_lt.le.trans (by dsimp [δ₁]; linarith))
    have hg_iter : ∀ m, m ≤ k + 1 → (φ ∘ f)^[m] (z 0) = z m := fun m hm ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hm)]
        exact hφ_map ⟨m, Nat.lt_of_succ_le hm⟩
    refine ⟨h (z 0), by rw [Metric.mem_closedBall, dist_eq_norm]; exact hh_bound (z 0),
      fun m hm ↦ ?_⟩
    rw [← (Function.Semiconj.iterate_right (fun v ↦ (hh_conj v).symm) m (z 0)), hg_iter m hm,
      norm_sub_rev]
    exact hh_bound (z m)
  choose wSeq hw_mem hw_bd using hstep
  obtain ⟨w, _, ψ, hψ_mono, hψ_tend⟩ := (isCompact_closedBall (z 0) (ε / 2)).tendsto_subseq hw_mem
  refine ⟨w, shadows_iff.mpr fun n ↦ ?_⟩
  have hzn_le : ‖z n - f^[n] w‖ ≤ ε / 2 := by
    have htend : Tendsto (fun m ↦ ‖z n - f^[n] (wSeq (ψ m))‖) atTop (𝓝 ‖z n - f^[n] w‖) :=
      ((continuous_const.sub (hf_cont.iterate n)).norm.continuousAt.tendsto).comp hψ_tend
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨n, fun m hm ↦
      hw_bd (ψ m) n (hm.trans ((hψ_mono.id_le m).trans (Nat.le_succ _)))⟩)
  rw [show x n - f^[n] w = (x n - z n) + (z n - f^[n] w) by abel]
  exact (norm_add_le _ _).trans (by linarith [(hz_close n).le])

/-- Every uniformly continuous, topologically stable, nowhere locally constant self-map of
$\mathbb{Z}_p$ has the shadowing property. -/
theorem proposition_topological_stability_implies_shadowing_padicInt {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p] → ℤ_[p]} (hf_uc : UniformContinuous f) (hf_ts : IsTopologicallyStable f)
    (hf_nlc : IsNowhereLocallyConstant f) : HasShadowing f :=
  hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant
    hf_uc.continuous hf_ts hf_nlc

/-- Every uniformly continuous, topologically stable, nowhere locally constant self-map of
$\mathbb{Q}_p$ has the shadowing property. -/
theorem proposition_topological_stability_implies_shadowing_padic {p : ℕ} [Fact p.Prime]
    {f : ℚ_[p] → ℚ_[p]} (hf_uc : UniformContinuous f) (hf_ts : IsTopologicallyStable f)
    (hf_nlc : IsNowhereLocallyConstant f) : HasShadowing f :=
  hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant
    hf_uc.continuous hf_ts hf_nlc

end TopologicalStabilityToShadowing

/-! ### Non-sufficiency of a single contractive right inverse -/

section SingleRightInverse

private lemma p_pos_real {p : ℕ} [hp : Fact p.Prime] : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
private lemma inv_p_le_one {p : ℕ} [hp : Fact p.Prime] : (p : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.out.one_lt.le)
private lemma inv_p_lt_one {p : ℕ} [hp : Fact p.Prime] : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
private lemma inv_p_pow_le {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a ≤ b) :
    ((p : ℝ)⁻¹) ^ b ≤ ((p : ℝ)⁻¹) ^ a :=
  pow_le_pow_of_le_one (inv_nonneg.mpr p_pos_real.le) inv_p_le_one h
private lemma inv_p_pow_lt {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a < b) :
    ((p : ℝ)⁻¹) ^ b < ((p : ℝ)⁻¹) ^ a :=
  pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr p_pos_real) inv_p_lt_one h
private lemma inv_p_pow_add_two_le {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((p : ℝ)⁻¹) ^ (k + 2) ≤ (p : ℝ) ^ (-(2 : ℤ)) := by
  simpa [zpow_neg, zpow_natCast] using inv_p_pow_le (p := p) (Nat.le_add_left 2 k)

private lemma inv_sq_mul_lt_of_lt_mul_sq {p : ℕ} [hp : Fact p.Prime] {a r : ℝ}
    (h : a < r * (p : ℝ) ^ 2) : ((p : ℝ)⁻¹) ^ 2 * a < r := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  calc ((p : ℝ)⁻¹) ^ 2 * a < ((p : ℝ)⁻¹) ^ 2 * (r * (p : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left h (pow_pos (inv_pos.mpr p_pos_real) 2)
    _ = r := by field_simp

private lemma inv_p_le_norm_of_gt_zpow_neg_two {p : ℕ} [hp : Fact p.Prime] {d : ℚ_[p]}
    (hgt : (p : ℝ) ^ (-(2 : ℤ)) < ‖d‖) : (p : ℝ)⁻¹ ≤ ‖d‖ := by
  have hne0 : d ≠ 0 := by
    rintro rfl; rw [norm_zero] at hgt; exact (zpow_pos p_pos_real (-(2 : ℤ))).not_ge hgt.le
  have hlt : (p : ℝ) ^ (-(2 : ℤ)) < (p : ℝ) ^ (-d.valuation) := by
    rwa [← Padic.norm_eq_zpow_neg_valuation hne0]
  have hval : -(1 : ℤ) ≤ -d.valuation := by
    have := (zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hlt; omega
  rw [Padic.norm_eq_zpow_neg_valuation hne0]
  simpa using zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le : (1 : ℝ) ≤ p) hval

private lemma digit_zero_eq_of_norm_sub_le {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : ‖x - y‖ ≤ (p : ℝ) ^ (-(1 : ℤ))) : x.digit 0 = y.digit 0 := by
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ y - x := Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 1).mp (by rwa [norm_sub_rev]))
  rw [PadicInt.digit_zero, PadicInt.digit_zero, ← PadicInt.val_toZModPow_eq_appr,
    ← PadicInt.val_toZModPow_eq_appr, (PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr hdvd]

private lemma digit_zero_one_eq_of_norm_sub_le {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : ‖x - y‖ ≤ (p : ℝ) ^ (-(2 : ℤ))) : x.digit 0 = y.digit 0 ∧ x.digit 1 = y.digit 1 := by
  have hdvd2 : (p : ℤ_[p]) ^ 2 ∣ y - x := Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 2).mp (by rwa [norm_sub_rev]))
  have ha1 : x.appr 1 = y.appr 1 := by
    rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr,
      (PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr ((pow_dvd_pow (p : ℤ_[p]) (by omega)).trans hdvd2)]
  have ha2 : x.appr 2 = y.appr 2 := by
    rw [← PadicInt.val_toZModPow_eq_appr, ← PadicInt.val_toZModPow_eq_appr,
      (PadicInt.toZModPow_eq_iff_dvd_sub 2).mpr hdvd2]
  exact ⟨by simpa [PadicInt.digit_zero] using ha1,
    by rw [PadicInt.digit_eq_appr_div, PadicInt.digit_eq_appr_div, ha2]⟩

private lemma digitShift_add_p_mul {p : ℕ} [hp : Fact p.Prime] (y t : ℤ_[p]) :
    (y + (p : ℤ_[p]) * t).digitShift = y.digitShift + t := by
  have hd0 : (y + (p : ℤ_[p]) * t).digit 0 = y.digit 0 := digit_zero_eq_of_norm_sub_le (by
    rw [add_sub_cancel_left, norm_mul, PadicInt.norm_p, zpow_neg_one]
    exact mul_le_of_le_one_right (inv_nonneg.mpr p_pos_real.le) (PadicInt.norm_le_one t))
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
  rw [mul_add, PadicInt.mul_digitShift, PadicInt.mul_digitShift, hd0]; ring

private lemma digit_zero_nat_add_p_mul {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a < p)
    (t : ℤ_[p]) : ((a : ℤ_[p]) + (p : ℤ_[p]) * t).digit 0 = a := by
  have hd0 : ((a : ℤ_[p]) + (p : ℤ_[p]) * t).digit 0 = (a : ℤ_[p]).digit 0 :=
    digit_zero_eq_of_norm_sub_le (by
      rw [add_sub_cancel_left, norm_mul, PadicInt.norm_p, zpow_neg_one]
      exact mul_le_of_le_one_right (inv_nonneg.mpr p_pos_real.le) (PadicInt.norm_le_one t))
  rw [hd0, PadicInt.digit_zero, PadicInt.appr_natCast, pow_one, Nat.mod_eq_of_lt ha]

private lemma digitShift_nat_add_p_mul {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : a < p)
    (t : ℤ_[p]) : ((a : ℤ_[p]) + (p : ℤ_[p]) * t).digitShift = t := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
  rw [PadicInt.mul_digitShift, digit_zero_nat_add_p_mul ha t]; ring

private lemma decomp_two_digits_props {p : ℕ} [Fact p.Prime] {a₀ a₁ : ℕ} (ha₀ : a₀ < p)
    (ha₁ : a₁ < p) (z : ℤ_[p]) :
    ((a₀ : ℤ_[p]) + (a₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z).digit 0 = a₀ ∧
    ((a₀ : ℤ_[p]) + (a₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z).digit 1 = a₁ ∧
    (PadicInt.digitShift (p := p))^[2]
      ((a₀ : ℤ_[p]) + (a₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z) = z := by
  rw [show (a₀ : ℤ_[p]) + (a₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z =
    (a₀ : ℤ_[p]) + (p : ℤ_[p]) * ((a₁ : ℤ_[p]) + (p : ℤ_[p]) * z) by ring]
  have hs := digitShift_nat_add_p_mul ha₀ ((a₁ : ℤ_[p]) + (p : ℤ_[p]) * z)
  refine ⟨digit_zero_nat_add_p_mul ha₀ _,
    by rw [← PadicInt.digit_digitShift, hs, digit_zero_nat_add_p_mul ha₁ z],
    by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hs,
      digitShift_nat_add_p_mul ha₁ z]⟩

private lemma eq_digit_decomp_two {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    x = (x.digit 0 : ℤ_[p]) + (x.digit 1 : ℤ_[p]) * (p : ℤ_[p]) +
      (p : ℤ_[p]) ^ 2 * ((PadicInt.digitShift (p := p))^[2] x) := by
  have h := PadicInt.eq_appr_add_pow_mul_iterate_digitShift x 2
  rw [PadicInt.appr_eq_sum_digit_mul_pow, Finset.sum_range_succ, Finset.sum_range_one] at h
  push_cast at h
  simpa [pow_zero, pow_one, mul_one, mul_comm (p : ℤ_[p]) (x.digit 1 : ℤ_[p])] using h

private lemma iterate_two_digitShift_add_sq_mul {p : ℕ} [Fact p.Prime] (y t : ℤ_[p]) :
    (PadicInt.digitShift (p := p))^[2] (y + (p : ℤ_[p]) ^ 2 * t) =
      (PadicInt.digitShift (p := p))^[2] y + t := by
  rw [show y + (p : ℤ_[p]) ^ 2 * t = y + (p : ℤ_[p]) * ((p : ℤ_[p]) * t) by ring]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, digitShift_add_p_mul]

private lemma not_hasShadowing_of_sq_lift {p : ℕ} [hp : Fact p.Prime]
    {X : Type*} [NormedAddCommGroup X] {f : X → X} {ζ : ℤ_[p] → ℤ_[p]}
    (emb : ℤ_[p] → X) (proj : X → ℤ_[p]) (hζ : ¬ HasShadowing ζ)
    (hemb_f : ∀ z, f (emb z) = emb (ζ z))
    (hemb_dist : ∀ z₁ z₂, ‖emb z₁ - emb z₂‖ = ((p : ℝ)⁻¹) ^ 2 * ‖z₁ - z₂‖)
    (hclose_diff : ∀ w z, ‖emb z - w‖ ≤ (p : ℝ) ^ (-(2 : ℤ)) →
      ‖z - proj w‖ * ((p : ℝ)⁻¹) ^ 2 ≤ ‖emb z - w‖ ∧ proj (f w) = ζ (proj w)) :
    ¬ HasShadowing f := by
  intro hshad; rw [hasShadowing_iff] at hshad; apply hζ; rw [hasShadowing_iff]; intro ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 := pow_pos (inv_pos.mpr p_pos_real) 2
  obtain ⟨δ', hδ', H⟩ := hshad (min (ε * (p : ℝ)⁻¹ ^ 2) ((p : ℝ)⁻¹ ^ 2))
    (lt_min (mul_pos hε hp_pos) hp_pos)
  refine ⟨δ' * (p : ℝ) ^ 2, mul_pos hδ' (pow_pos p_pos_real 2), fun z hz ↦ ?_⟩
  obtain ⟨w, hw⟩ := H (fun n ↦ emb (z n)) (isPseudoOrbit_iff.mpr fun n ↦ by
    rw [hemb_f, hemb_dist]; have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    calc ((p : ℝ)⁻¹) ^ 2 * ‖ζ (z n) - z (n + 1)‖ ≤ ((p : ℝ)⁻¹) ^ 2 * (δ' * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (isPseudoOrbit_iff.mp hz n) hp_pos.le
      _ = δ' := by field_simp)
  rw [shadows_iff] at hw
  have hstep : ∀ n, ‖z n - proj (f^[n] w)‖ ≤ ε ∧ proj (f^[n] w) = ζ^[n] (proj w) := fun n ↦ by
    induction n with
    | zero =>
      have h0 := hclose_diff w (z 0) (by
        simpa [zpow_neg, zpow_natCast] using (hw 0).trans (min_le_right _ _))
      exact ⟨(mul_le_mul_iff_left₀ hp_pos).mp (h0.1.trans ((hw 0).trans (min_le_left _ _))), rfl⟩
    | succ n ih =>
      have hn1 := hclose_diff (f^[n + 1] w) (z (n + 1)) (by
        simpa [zpow_neg, zpow_natCast] using (hw (n + 1)).trans (min_le_right _ _))
      have hn := hclose_diff (f^[n] w) (z n) (by
        simpa [zpow_neg, zpow_natCast] using (hw n).trans (min_le_right _ _))
      refine ⟨(mul_le_mul_iff_left₀ hp_pos).mp (hn1.1.trans ((hw (n + 1)).trans (min_le_left _ _))),
        ?_⟩
      rw [Function.iterate_succ_apply' f, Function.iterate_succ_apply' ζ, hn.2, ih.2]
  exact ⟨proj w, shadows_iff.mpr fun n ↦ (hstep n).2 ▸ (hstep n).1⟩

private lemma not_isLipschitzStructurallyStable_of_fix_open {X : Type*} [NormedAddCommGroup X]
    {f : X → X} {U₀ : Set X} (hU₀_open : IsOpen U₀) (hU₀_ne : U₀.Nonempty)
    (hfix : ∀ u ∈ U₀, f u = u) (φ_fn : ∀ δ : ℝ, 0 < δ → X → X)
    (hφ_dl : ∀ δ (hδ : 0 < δ), IsDeltaLipschitz (φ_fn δ hδ) δ)
    (hnfix : ∀ δ (hδ : 0 < δ) (x : X) {r : ℝ}, 0 < r →
      ∃ y ∈ Metric.ball x r, f y + φ_fn δ hδ y ≠ y) :
    ¬ IsLipschitzStructurallyStable f := by
  intro hlss; rw [isLipschitzStructurallyStable_iff] at hlss; obtain ⟨δ, hδ, H⟩ := hlss
  obtain ⟨h, hh⟩ := isTopologicallyConjugate_iff.mp (H (φ_fn δ hδ) (hφ_dl δ hδ))
  obtain ⟨u₀, hu₀⟩ := hU₀_ne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hU₀_open.preimage h.continuous) (h.symm u₀)
    (by simpa using hu₀)
  obtain ⟨y, hy_ball, hy_neq⟩ := hnfix δ hδ (h.symm u₀) hr
  exact hy_neq (h.injective ((hh y).symm.trans (hfix (h y) (hsub hy_ball))))

private lemma not_isOpen_singleton_padicInt {p : ℕ} [hp : Fact p.Prime] (x : ℤ_[p]) :
    ¬ IsOpen ({x} : Set ℤ_[p]) := by
  intro hx; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hx x rfl
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
  exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_eq_left.mp (hsub (by
    simpa [Metric.mem_ball, dist_eq_norm, norm_pow, PadicInt.norm_p, zpow_neg, zpow_natCast]
      using hk)))

private lemma exists_nonshadowing_nlc_padicInt {p : ℕ} [hp : Fact p.Prime] :
    ∃ ζ : ℤ_[p] → ℤ_[p], Continuous ζ ∧ IsNowhereLocallyConstant ζ ∧ ¬ HasShadowing ζ ∧
      ∀ u : ℤ_[p], ∀ r > 0, ∃ v ∈ Metric.ball u r, ζ v ≠ v := by
  let S := SymbolicDynamics.FullShift.sunnySideUpSubshift
  let sZero : ↥S := ⟨fun _ ↦ false, fun _ _ _ h ↦ Bool.false_ne_true h.1⟩
  let e : ℕ → ↥S := fun k ↦
    ⟨fun n ↦ decide (n = k), SymbolicDynamics.FullShift.single_true_mem_sunnySideUpSubshift k⟩
  have : Nonempty (↥S × ℤ_[p]) := ⟨(sZero, 0)⟩
  have : SecondCountableTopology ↥S :=
    TopologicalSpace.secondCountableTopology_induced ↥S (ℕ → Bool) Subtype.val
  have hnoX : ∀ q : ↥S × ℤ_[p], ¬ IsOpen ({q} : Set (↥S × ℤ_[p])) := fun q hq ↦ by
    have heq : (fun y : ℤ_[p] ↦ (q.1, y)) ⁻¹' ({q} : Set (↥S × ℤ_[p])) = {q.2} := by
      ext y; simp [Prod.ext_iff]
    exact not_isOpen_singleton_padicInt q.2
      (heq ▸ hq.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨eX⟩ := TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated (↥S × ℤ_[p]) hnoX
  obtain ⟨eZ⟩ :=
    TopologicalSpace.nonempty_homeomorph_nat_bool_of_no_isolated ℤ_[p] not_isOpen_singleton_padicInt
  let w : (↥S × ℤ_[p]) ≃ₜ ℤ_[p] := eX.trans eZ.symm
  let T : (↥S × ℤ_[p]) → (↥S × ℤ_[p]) :=
    fun q ↦ (S.restrictShift 1 q.1, PadicInt.digitShift q.2)
  have hT_cont : Continuous T := ((S.continuous_restrictShift 1).comp continuous_fst).prodMk
    (PadicInt.continuous_digitShift.comp continuous_snd)
  let ζ : ℤ_[p] → ℤ_[p] := fun z ↦ w (T (w.symm z))
  have hball_shift : ∀ (s : ↥S) (y : ℤ_[p]) {ε : ℝ}, 0 < ε →
      ∃ k : ℕ, w (s, y + (p : ℤ_[p]) ^ (k + 1)) ∈ Metric.ball (w (s, y)) ε := fun s y ε hε ↦ by
    obtain ⟨r, hr, hwr⟩ := Metric.continuousAt_iff.mp
      (w.continuous.comp (continuous_const.prodMk continuous_id) :
        Continuous fun y' : ℤ_[p] ↦ w (s, y')).continuousAt ε hε
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
    refine ⟨k, hwr ?_⟩; rw [dist_eq_norm, add_sub_cancel_left, norm_pow, PadicInt.norm_p]
    exact (inv_p_pow_le (Nat.le_succ k)).trans_lt (by simpa [zpow_neg, zpow_natCast] using hk)
  refine ⟨ζ, w.continuous.comp (hT_cont.comp w.symm.continuous), ?_, ?_, ?_⟩
  · simp only [isNowhereLocallyConstant_iff, isLocallyConstantAt_iff]
    rintro z ⟨ε, hε, c, hc⟩; let s := (w.symm z).1; let y := (w.symm z).2
    have hwz : w (s, y) = z := w.apply_symm_apply z; obtain ⟨k, hk⟩ := hball_shift s y hε
    have hT_eq : T (s, y + (p : ℤ_[p]) ^ (k + 1)) = T (s, y) := w.injective (by
      simpa [ζ, w.symm_apply_apply] using (hc (w (s, y + (p : ℤ_[p]) ^ (k + 1)))
        (by rw [← hwz]; exact hk)).trans
        (hc (w (s, y)) (by rw [hwz]; exact Metric.mem_ball_self hε)).symm)
    have hds : (y + (p : ℤ_[p]) * (p : ℤ_[p]) ^ k).digitShift = y.digitShift := by
      simpa [T, pow_succ', Prod.ext_iff] using congrArg Prod.snd hT_eq
    rw [digitShift_add_p_mul] at hds
    exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_eq_left.mp hds)
  · intro hshad; rw [hasShadowing_iff] at hshad
    let U₁ : Set (↥S × ℤ_[p]) := { q | q.1.1 0 = true }
    let U₂ : Set (↥S × ℤ_[p]) := { q | q.1.1 0 = false }
    have hU₁ : IsClosed U₁ := isClosed_singleton.preimage
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
    have hU₂ : IsClosed U₂ := isClosed_singleton.preimage
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := ((hU₁.isCompact.image w.continuous).prod
      (hU₂.isCompact.image w.continuous)).exists_isMinOn
      (Set.Nonempty.prod ⟨w (e 0, 0), ⟨e 0, 0⟩, by simp [U₁, e], rfl⟩
        ⟨w (sZero, 0), ⟨sZero, 0⟩, by simp [U₂, sZero], rfl⟩)
      (continuous_fst.sub continuous_snd).norm.continuousOn
    have hab_ne : a₀ ≠ b₀ := by
      rintro rfl; obtain ⟨q₁, hq₁, h1⟩ := ha₀; obtain ⟨q₂, hq₂, h2⟩ := hb₀
      rw [w.injective (h1.trans h2.symm)] at hq₁
      exact (by simp : true ≠ false) (hq₁.symm.trans hq₂)
    let ε : ℝ := ‖a₀ - b₀‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne))
    have hsep : ∀ a ∈ w '' U₁, ∀ b ∈ w '' U₂, ε < ‖a - b‖ := fun a ha b hb ↦
      (half_lt_self (norm_pos_iff.mpr (sub_ne_zero.mpr hab_ne))).trans_le
        (hmin (Set.mk_mem_prod ha hb))
    obtain ⟨δ, hδ, H⟩ := hshad ε hε
    have he_tend : Tendsto (fun N : ℕ ↦ (e N : ↥S)) atTop (𝓝 sZero) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro i
      exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨i + 1, fun N hN ↦ by
        simp [e, sZero, Nat.ne_of_lt (by omega : i < N)]⟩)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
      ((w.continuous.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ↥S ↦
        (0 : ℤ_[p])))).continuousAt.tendsto.comp he_tend) δ hδ)
    have hds0 : (0 : ℤ_[p]).digitShift = 0 := mul_left_cancel₀
      (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
      (by rw [PadicInt.mul_digitShift, PadicInt.zero_digit, Nat.cast_zero, sub_zero, mul_zero])
    have hTe0 : T (e 0, 0) = (sZero, 0) := Prod.ext (Subtype.ext (funext fun i ↦ by
      dsimp only [T]; rw [SymbolicDynamics.FullShift.Subshift.coe_restrictShift,
        SymbolicDynamics.FullShift.shift_apply]; simp [e, sZero])) hds0
    have hTeS : ∀ m, T (e (m + 1), 0) = (e m, 0) := fun m ↦ Prod.ext (Subtype.ext (funext fun i ↦ by
      dsimp only [T]; rw [SymbolicDynamics.FullShift.Subshift.coe_restrictShift,
        SymbolicDynamics.FullShift.shift_apply]; simp [e, add_comm 1 i])) hds0
    have hTs0 : T (sZero, 0) = (sZero, 0) := Prod.ext (Subtype.ext (funext fun _ ↦ rfl)) hds0
    let x : ℕ → ℤ_[p] := fun n ↦
      if n = 0 then w (e 0, 0) else if n ≤ N + 1 then w (e (N + 1 - n), 0) else w (sZero, 0)
    obtain ⟨z, hz⟩ := H x (isPseudoOrbit_iff.mpr fun n ↦ by
      rcases n with _ | n
      · have h0 : x 0 = w (e 0, 0) := by dsimp only [x]; exact ite_eq_left rfl
        have h1 : x 1 = w (e N, 0) := by
          dsimp only [x]; rw [ite_eq_right one_ne_zero, ite_eq_left (by omega), Nat.add_sub_cancel]
        rw [h0, h1, show ζ (w (e 0, 0)) = w (sZero, 0) by simp [ζ, w.symm_apply_apply, hTe0],
          norm_sub_rev, ← dist_eq_norm]; exact (hN N le_rfl).le
      · by_cases hn : n + 1 ≤ N
        · have h1 : x (n + 1) = w (e (N - n), 0) := by
            dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_left (by omega),
              show N + 1 - (n + 1) = N - n by omega]
          have h2 : x (n + 2) = w (e (N - n - 1), 0) := by
            dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_left (by omega),
              show N + 1 - (n + 2) = N - n - 1 by omega]
          rw [h1, h2, show N - n = (N - n - 1) + 1 by omega]
          simp [ζ, w.symm_apply_apply, hTeS, hδ.le]
        · by_cases hne : n + 1 = N + 1
          · have h1 : x (n + 1) = w (e 0, 0) := by
              dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_left (by omega), hne,
                Nat.sub_self]
            have h2 : x (n + 2) = w (sZero, 0) := by
              dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
            rw [h1, h2]; simp [ζ, w.symm_apply_apply, hTe0, hδ.le]
          · have h1 : x (n + 1) = w (sZero, 0) := by
              dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (by omega)]
            have h2 : x (n + 2) = w (sZero, 0) := by
              dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (by omega)]
            rw [h1, h2]; simp [ζ, w.symm_apply_apply, hTs0, hδ.le])
    rw [shadows_iff] at hz; let q := w.symm z
    have hiter : ∀ k, ζ^[k] z = w (T^[k] q) := fun k ↦ by
      induction k with
      | zero => simp [q]
      | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp [ζ]
    have hshift_coord : ∀ (q₀ : ↥S × ℤ_[p]) (k : ℕ), (T^[k] q₀).1.1 0 = q₀.1.1 k := fun q₀ k ↦ by
      induction k generalizing q₀ with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, ih (T q₀)]; dsimp only [T]
        rw [SymbolicDynamics.FullShift.Subshift.coe_restrictShift,
          SymbolicDynamics.FullShift.shift_apply, add_comm]
    have hq0 : q.1.1 0 = true := by
      by_contra hne; have h0 := hz 0; dsimp only [x] at h0; rw [ite_eq_left rfl, hiter 0] at h0
      exact (hsep _ ⟨(e 0, 0), by simp [U₁, e], rfl⟩ _
        ⟨q, by simpa [U₂] using hne, rfl⟩).not_ge h0
    have hqN : q.1.1 (N + 1) = true := by
      by_contra hne
      have hN1 : x (N + 1) = w (e 0, 0) := by
        dsimp only [x]; rw [ite_eq_right (Nat.succ_ne_zero N), ite_eq_left le_rfl, Nat.sub_self]
      have hbd := hz (N + 1); rw [hN1, hiter (N + 1)] at hbd
      have hcoord : (T^[N + 1] q).1.1 0 = false := by
        rw [hshift_coord q (N + 1)]; exact Bool.eq_false_iff.mpr hne
      exact (hsep _ ⟨(e 0, 0), by simp [U₁, e], rfl⟩ _ ⟨T^[N + 1] q, hcoord, rfl⟩).not_ge hbd
    exact q.1.2 0 (N + 1) (by omega) ⟨hq0, hqN⟩
  · intro u r hr; let s := (w.symm u).1; let y := (w.symm u).2
    have hwu : w (s, y) = u := w.apply_symm_apply u; obtain ⟨k, hk⟩ := hball_shift s y hr
    by_cases hfix : ζ u = u
    · refine ⟨w (s, y + (p : ℤ_[p]) ^ (k + 1)), hwu ▸ hk, fun hfix' ↦ ?_⟩
      have h1 : T (s, y) = (s, y) := w.injective (by simpa [ζ, hwu, w.symm_apply_apply] using hfix)
      have h2 : T (s, y + (p : ℤ_[p]) ^ (k + 1)) = (s, y + (p : ℤ_[p]) ^ (k + 1)) :=
        w.injective (by simpa [ζ, w.symm_apply_apply] using hfix')
      have hds2 : (y + (p : ℤ_[p]) * (p : ℤ_[p]) ^ k).digitShift = y + (p : ℤ_[p]) ^ (k + 1) := by
        simpa [T, pow_succ'] using congrArg Prod.snd h2
      have hds1 : y.digitShift = y := by simpa [T] using congrArg Prod.snd h1
      rw [digitShift_add_p_mul, hds1] at hds2
      have hnorm_eq := congrArg norm (add_left_cancel hds2)
      simp only [norm_pow, PadicInt.norm_p] at hnorm_eq
      exact (inv_p_pow_lt (p := p) (Nat.lt_succ_self k)).ne' hnorm_eq
    · exact ⟨u, Metric.mem_ball_self hr, hfix⟩

private noncomputable def sriMapZp {p : ℕ} [Fact p.Prime] (ζ : ℤ_[p] → ℤ_[p]) (x : ℤ_[p]) :
    ℤ_[p] :=
  let a₀ := x.digit 0; let a₁ := x.digit 1; let z := (PadicInt.digitShift (p := p))^[2] x
  if a₀ = 0 then x else if a₁ = 0 then z
  else (a₀ : ℤ_[p]) + (a₁ : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * ζ z

private lemma sriZp_sq_shift_props {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (z' : ℤ_[p]) :
    let y' := (x.digit 0 : ℤ_[p]) + (x.digit 1 : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z'
    ‖y' - x‖ = ((p : ℝ)⁻¹) ^ 2 * ‖z' - (PadicInt.digitShift (p := p))^[2] x‖ ∧
      y'.digit 0 = x.digit 0 ∧ y'.digit 1 = x.digit 1 ∧
      (PadicInt.digitShift (p := p))^[2] y' = z' := by
  intro y'; have hdp := decomp_two_digits_props (x.digit_lt 0) (x.digit_lt 1) z'
  refine ⟨?_, hdp.1, hdp.2.1, hdp.2.2⟩
  conv_lhs => arg 1; arg 2; rw [eq_digit_decomp_two x]
  rw [show y' - ((x.digit 0 : ℤ_[p]) + (x.digit 1 : ℤ_[p]) * (p : ℤ_[p]) +
    (p : ℤ_[p]) ^ 2 * (PadicInt.digitShift (p := p))^[2] x) =
    (p : ℤ_[p]) ^ 2 * (z' - (PadicInt.digitShift (p := p))^[2] x) by dsimp [y']; ring,
    norm_mul, norm_pow, PadicInt.norm_p]

private lemma continuous_sriMapZp {p : ℕ} [hp : Fact p.Prime] {ζ : ℤ_[p] → ℤ_[p]}
    (hζ : Continuous ζ) : Continuous (sriMapZp ζ) := by
  rw [continuous_iff_continuousAt]; intro x
  have hnhds : Metric.closedBall x ((p : ℝ) ^ (-(2 : ℤ))) ∈ 𝓝 x :=
    (IsUltrametricDist.isOpen_closedBall x
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mem_nhds
      (Metric.mem_closedBall_self (zpow_pos p_pos_real _).le)
  have hdig : ∀ y ∈ Metric.closedBall x ((p : ℝ) ^ (-(2 : ℤ))),
      y.digit 0 = x.digit 0 ∧ y.digit 1 = x.digit 1 := fun y hy ↦
    digit_zero_one_eq_of_norm_sub_le (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
  have hsh : Continuous (fun y : ℤ_[p] ↦ (PadicInt.digitShift (p := p))^[2] y) :=
    PadicInt.continuous_digitShift.iterate 2
  by_cases h0 : x.digit 0 = 0
  · refine continuousAt_id.congr (EventuallyEq.symm ?_)
    filter_upwards [hnhds] with y hy
    dsimp only [sriMapZp]; rw [ite_eq_left ((hdig y hy).1.trans h0)]; rfl
  · by_cases h1 : x.digit 1 = 0
    · refine hsh.continuousAt.congr (EventuallyEq.symm ?_)
      filter_upwards [hnhds] with y hy; dsimp only [sriMapZp]
      rw [ite_eq_right ((hdig y hy).1.symm ▸ h0), ite_eq_left ((hdig y hy).2.trans h1)]
    · let g : ℤ_[p] → ℤ_[p] := fun y ↦ (x.digit 0 : ℤ_[p]) + (x.digit 1 : ℤ_[p]) * (p : ℤ_[p]) +
        (p : ℤ_[p]) ^ 2 * ζ ((PadicInt.digitShift (p := p))^[2] y)
      have hg : Continuous g := continuous_const.add (continuous_const.mul (hζ.comp hsh))
      refine hg.continuousAt.congr (EventuallyEq.symm ?_)
      filter_upwards [hnhds] with y hy; dsimp only [sriMapZp, g]
      rw [ite_eq_right ((hdig y hy).1.symm ▸ h0), ite_eq_right ((hdig y hy).2.symm ▸ h1),
        (hdig y hy).1, (hdig y hy).2]

private lemma isNowhereLocallyConstant_sriMapZp {p : ℕ} [hp : Fact p.Prime] {ζ : ℤ_[p] → ℤ_[p]}
    (hζ_nlc : IsNowhereLocallyConstant ζ) : IsNowhereLocallyConstant (sriMapZp ζ) := by
  simp only [isNowhereLocallyConstant_iff, isLocallyConstantAt_iff]
  rintro x ⟨r, hr, c, hc⟩; obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
  let y : ℤ_[p] := x + (p : ℤ_[p]) ^ (k + 2)
  have hy_norm : ‖y - x‖ < r := by
    rw [show y - x = (p : ℤ_[p]) ^ (k + 2) by simp [y], norm_pow, PadicInt.norm_p]
    exact (inv_p_pow_le (Nat.le_add_right k 2)).trans_lt
      (by simpa [zpow_neg, zpow_natCast] using hk)
  have hfx_eq := (hc y (Metric.mem_ball.mpr hy_norm)).trans (hc x (Metric.mem_ball_self hr)).symm
  have hdig : y.digit 0 = x.digit 0 ∧ y.digit 1 = x.digit 1 := digit_zero_one_eq_of_norm_sub_le (by
    rw [show y - x = (p : ℤ_[p]) ^ (k + 2) by simp [y], norm_pow, PadicInt.norm_p]
    exact inv_p_pow_add_two_le k)
  have hsh_y : (PadicInt.digitShift (p := p))^[2] y =
      (PadicInt.digitShift (p := p))^[2] x + (p : ℤ_[p]) ^ k := by
    dsimp only [y]; rw [show (p : ℤ_[p]) ^ (k + 2) = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ k by ring]
    exact iterate_two_digitShift_add_sq_mul x _
  by_cases h0 : x.digit 0 = 0
  · dsimp only [sriMapZp] at hfx_eq; rw [ite_eq_left (hdig.1.trans h0), ite_eq_left h0] at hfx_eq
    exact pow_ne_zero (k + 2) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (add_eq_left.mp (show x + (p : ℤ_[p]) ^ (k + 2) = x from hfx_eq))
  · by_cases h1 : x.digit 1 = 0
    · dsimp only [sriMapZp] at hfx_eq
      rw [ite_eq_right (hdig.1.symm ▸ h0), ite_eq_left (hdig.2.trans h1), ite_eq_right h0,
        ite_eq_left h1, hsh_y] at hfx_eq
      exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_eq_left.mp hfx_eq)
    · refine isNowhereLocallyConstant_iff.mp hζ_nlc ((PadicInt.digitShift (p := p))^[2] x)
        (isLocallyConstantAt_iff.mpr ⟨r * (p : ℝ) ^ 2, mul_pos hr (pow_pos p_pos_real 2),
          ζ ((PadicInt.digitShift (p := p))^[2] x), fun z' hz' ↦ ?_⟩)
      let y' := (x.digit 0 : ℤ_[p]) + (x.digit 1 : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z'
      obtain ⟨hdist, hd0, hd1, hsh'⟩ := sriZp_sq_shift_props x z'
      have hy'_ball : y' ∈ Metric.ball x r := by
        rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢; rw [hdist]
        exact inv_sq_mul_lt_of_lt_mul_sq hz'
      have hfy' := (hc y' hy'_ball).trans (hc x (Metric.mem_ball_self hr)).symm
      dsimp only [sriMapZp] at hfy'
      rw [hd0, hd1, hsh', ite_eq_right h0, ite_eq_right h1, ite_eq_right h0,
        ite_eq_right h1] at hfy'
      exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero))
        (by linear_combination hfy')

/-- On $\mathbb{Z}_p$, there exists a continuous self-map admitting a contractive right inverse
that is neither shadowing, nor Lipschitz structurally stable, nor topologically stable. -/
theorem exists_rightInverse_contraction_not_shadowing_not_stable_padicInt {p : ℕ}
    [hp : Fact p.Prime] :
    ∃ f : ℤ_[p] → ℤ_[p], Continuous f ∧
      (∃ R : ℤ_[p] → ℤ_[p], IsContraction R ∧ ∀ x, f (R x) = x) ∧
      ¬ HasShadowing f ∧ ¬ IsLipschitzStructurallyStable f ∧ ¬ IsTopologicallyStable f := by
  obtain ⟨ζ, hζ_cont, hζ_nlc, hζ_nshad, hζ_nfix⟩ := exists_nonshadowing_nlc_padicInt (p := p)
  let R : ℤ_[p] → ℤ_[p] := fun z ↦ 1 + (p : ℤ_[p]) ^ 2 * z
  have hR_contr : IsContraction R := isContraction_iff.mpr ⟨(p : ℝ)⁻¹ ^ 2,
    (pow_pos (inv_pos.mpr p_pos_real) 2).le,
    pow_lt_one₀ (inv_nonneg.mpr p_pos_real.le) inv_p_lt_one (by decide), fun x y ↦ by
      rw [show R x - R y = (p : ℤ_[p]) ^ 2 * (x - y) by dsimp [R]; ring, norm_mul, norm_pow,
        PadicInt.norm_p]⟩
  have hR_inv : ∀ x, sriMapZp ζ (R x) = x := fun x ↦ by
    have hdp := decomp_two_digits_props hp.out.one_lt hp.out.pos x
    rw [show ((1 : ℕ) : ℤ_[p]) + ((0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * x = R x by
      simp [R]] at hdp
    dsimp only [sriMapZp]; rw [hdp.1, hdp.2.1, hdp.2.2, ite_eq_right one_ne_zero, ite_eq_left rfl]
  let emb : ℤ_[p] → ℤ_[p] := fun z ↦ 1 + (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z
  have hf_nshad : ¬ HasShadowing (sriMapZp ζ) :=
    not_hasShadowing_of_sq_lift emb (fun w ↦ (PadicInt.digitShift (p := p))^[2] w) hζ_nshad
      (fun z ↦ by
        have hdp := decomp_two_digits_props hp.out.one_lt hp.out.one_lt z
        rw [show ((1 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z =
          emb z by simp [emb]] at hdp
        dsimp only [sriMapZp]; rw [hdp.1, hdp.2.1, hdp.2.2, ite_eq_right one_ne_zero,
          ite_eq_right one_ne_zero]; dsimp [emb]; norm_num)
      (fun z₁ z₂ ↦ by
        rw [show emb z₁ - emb z₂ = (p : ℤ_[p]) ^ 2 * (z₁ - z₂) by dsimp [emb]; ring, norm_mul,
          norm_pow, PadicInt.norm_p])
      (fun w z hw ↦ by
        have hdp := decomp_two_digits_props hp.out.one_lt hp.out.one_lt z
        rw [show ((1 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z =
          emb z by simp [emb]] at hdp
        have hdig := digit_zero_one_eq_of_norm_sub_le hw
        have h0 : w.digit 0 = 1 := hdig.1.symm.trans hdp.1
        have h1 : w.digit 1 = 1 := hdig.2.symm.trans hdp.2.1
        refine ⟨?_, ?_⟩
        · have hsub : emb z - w = (p : ℤ_[p]) ^ 2 * (z - (PadicInt.digitShift (p := p))^[2] w) := by
            conv_lhs => arg 2; rw [eq_digit_decomp_two w]
            rw [h0, h1]; dsimp [emb]; ring
          rw [hsub, norm_mul, norm_pow, PadicInt.norm_p, mul_comm]
        · dsimp only [sriMapZp]; rw [h0, h1, ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
          simpa using (decomp_two_digits_props hp.out.one_lt hp.out.one_lt _).2.2)
  have hU₀_open : IsOpen { u : ℤ_[p] | u.digit 0 = 0 } := Metric.isOpen_iff.mpr fun u hu ↦
    ⟨(p : ℝ) ^ (-(1 : ℤ)), zpow_pos p_pos_real _, fun v hv ↦
      (digit_zero_eq_of_norm_sub_le (Metric.mem_ball.mp hv).le).trans hu⟩
  let φ_fn : ∀ δ : ℝ, 0 < δ → ℤ_[p] → ℤ_[p] := fun δ hδ x ↦
    if x.digit 0 = 0 then (p : ℤ_[p]) ^ ((PadicInt.exists_pow_neg_lt p hδ).choose + 1) else 0
  have hf_nlss : ¬ IsLipschitzStructurallyStable (sriMapZp ζ) := by
    refine not_isLipschitzStructurallyStable_of_fix_open hU₀_open ⟨0, PadicInt.zero_digit 0⟩
      (fun u hu ↦ by have hu0 : u.digit 0 = 0 := hu; dsimp only [sriMapZp]; rw [ite_eq_left hu0])
      φ_fn (fun δ hδ ↦ ?_) (fun δ hδ x₀ r hr ↦ ?_)
    · let k := (PadicInt.exists_pow_neg_lt p hδ).choose
      have hk := (PadicInt.exists_pow_neg_lt p hδ).choose_spec
      have hpow_le : (p : ℝ)⁻¹ ^ (k + 1) ≤ δ :=
        (inv_p_pow_le (Nat.le_succ k)).trans (by simpa [k, zpow_neg, zpow_natCast] using hk.le)
      have hbd : ∀ x, ‖φ_fn δ hδ x‖ ≤ δ := fun x ↦ by
        dsimp only [φ_fn]; split_ifs
        · rw [norm_pow, PadicInt.norm_p]; exact hpow_le
        · rw [norm_zero]; exact hδ.le
      refine isDeltaLipschitz_iff.mpr ⟨fun x y ↦ ?_, hbd⟩
      by_cases hxy : x.digit 0 = y.digit 0
      · have h0 : φ_fn δ hδ x = φ_fn δ hδ y := by
          dsimp only [φ_fn]; by_cases hx0 : x.digit 0 = 0
          · rw [ite_eq_left hx0, ite_eq_left (hxy ▸ hx0)]
          · rw [ite_eq_right hx0, ite_eq_right (hxy ▸ hx0)]
        rw [h0, sub_self, norm_zero]; exact mul_nonneg hδ.le (norm_nonneg _)
      · have hnorm1 : ‖x - y‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (by
          by_contra! hlt
          exact hxy (digit_zero_eq_of_norm_sub_le ((PadicInt.norm_le_pow_iff_mem_span_pow (x - y)
            1).mpr (Ideal.mem_span_singleton.mpr
              (by rw [pow_one]; exact (PadicInt.norm_lt_one_iff_dvd _).mp hlt)))))
        rw [hnorm1, mul_one, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hbd x)
          (by rw [norm_neg]; exact hbd y))
    · by_cases h0 : x₀.digit 0 = 0
      · refine ⟨x₀, Metric.mem_ball_self hr, fun heq ↦ ?_⟩
        dsimp only [sriMapZp, φ_fn] at heq; rw [ite_eq_left h0, ite_eq_left h0, add_eq_left] at heq
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero) heq
      · by_cases h1 : x₀.digit 1 = 0
        · obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hr
          let x₁ : ℤ_[p] := x₀ + (p : ℤ_[p]) ^ (m + 2)
          have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by
            rw [Metric.mem_ball, dist_eq_norm, show x₁ - x₀ = (p : ℤ_[p]) ^ (m + 2) by simp [x₁],
              norm_pow, PadicInt.norm_p]
            exact (inv_p_pow_le (Nat.le_add_right m 2)).trans_lt
              (by simpa [zpow_neg, zpow_natCast] using hm)
          have hdig₁ := digit_zero_one_eq_of_norm_sub_le (by
            rw [show x₁ - x₀ = (p : ℤ_[p]) ^ (m + 2) by simp [x₁], norm_pow, PadicInt.norm_p]
            exact inv_p_pow_add_two_le m)
          by_cases hfx₀ : sriMapZp ζ x₀ + φ_fn δ hδ x₀ = x₀
          · refine ⟨x₁, hx₁_ball, fun hfx₁ ↦ ?_⟩
            dsimp only [sriMapZp, φ_fn] at hfx₀ hfx₁
            rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, add_zero] at hfx₀
            rw [ite_eq_right (hdig₁.1.symm ▸ h0), ite_eq_left (hdig₁.2.trans h1),
              ite_eq_right (hdig₁.1.symm ▸ h0), add_zero] at hfx₁
            have hsh₁ : (PadicInt.digitShift (p := p))^[2] x₁ =
                (PadicInt.digitShift (p := p))^[2] x₀ + (p : ℤ_[p]) ^ m := by
              dsimp only [x₁]; rw [show (p : ℤ_[p]) ^ (m + 2) = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ m by
                ring]; exact iterate_two_digitShift_add_sq_mul x₀ _
            have hnorm_eq := congrArg norm (show (p : ℤ_[p]) ^ m = (p : ℤ_[p]) ^ (m + 2) by
              have hdiff : (PadicInt.digitShift (p := p))^[2] x₁ -
                (PadicInt.digitShift (p := p))^[2] x₀ = x₁ - x₀ := by rw [hfx₁, hfx₀]
              rw [hsh₁, add_sub_cancel_left] at hdiff; simpa [x₁] using hdiff)
            simp only [norm_pow, PadicInt.norm_p] at hnorm_eq
            exact (inv_p_pow_lt (p := p) (by omega : m < m + 2)).ne' hnorm_eq
          · exact ⟨x₀, Metric.mem_ball_self hr, hfx₀⟩
        · obtain ⟨z', hz'_ball, hz'_nfix⟩ := hζ_nfix ((PadicInt.digitShift (p := p))^[2] x₀)
            (r * (p : ℝ) ^ 2) (mul_pos hr (pow_pos p_pos_real 2))
          let x₁ := (x₀.digit 0 : ℤ_[p]) + (x₀.digit 1 : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z'
          obtain ⟨hdist, hd0, hd1, hsh'⟩ := sriZp_sq_shift_props x₀ z'
          refine ⟨x₁, ?_, fun hfx₁ ↦ ?_⟩
          · rw [Metric.mem_ball, dist_eq_norm] at hz'_ball ⊢; rw [hdist]
            exact inv_sq_mul_lt_of_lt_mul_sq hz'_ball
          · dsimp only [sriMapZp, φ_fn] at hfx₁
            rw [hd0, hd1, hsh', ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, add_zero] at hfx₁
            exact hz'_nfix (mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero))
              (by linear_combination hfx₁))
  exact ⟨sriMapZp ζ, continuous_sriMapZp hζ_cont, ⟨R, hR_contr, hR_inv⟩, hf_nshad, hf_nlss,
    fun hts ↦ hf_nshad (hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant
      (continuous_sriMapZp hζ_cont) hts (isNowhereLocallyConstant_sriMapZp hζ_nlc))⟩

private noncomputable def sriMapQp {p : ℕ} [Fact p.Prime] (ζ : ℤ_[p] → ℤ_[p])
    (y : ℚ_[p]) : ℚ_[p] :=
  let z := padicIntPart y
  if z.digit 1 = 1 then
    (p : ℚ_[p])⁻¹ * (padicFract y + (z.digit 0 : ℚ_[p])) +
      (((PadicInt.digitShift (p := p))^[2] z : ℤ_[p]) : ℚ_[p])
  else if z.digit 0 = 0 ∧ z.digit 1 = 0 then y
  else
    padicFract y + (z.digit 0 : ℚ_[p]) + (z.digit 1 : ℚ_[p]) * (p : ℚ_[p]) +
      (p : ℚ_[p]) ^ 2 * ((ζ ((PadicInt.digitShift (p := p))^[2] z) : ℤ_[p]) : ℚ_[p])

private noncomputable def sriRightInvQp {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  (p : ℚ_[p]) * padicFract x + (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * (padicIntPart x : ℚ_[p])

private lemma sriQp_local {p : ℕ} [hp : Fact p.Prime] (y y' : ℚ_[p])
    (hy : ‖y' - y‖ ≤ (p : ℝ) ^ (-(2 : ℤ))) :
    padicFract y' = padicFract y ∧ (padicIntPart y').digit 0 = (padicIntPart y).digit 0 ∧
      (padicIntPart y').digit 1 = (padicIntPart y).digit 1 := by
  have hfr := padicFract_eq_of_norm_sub_le_one
    (hy.trans (zpow_le_one_of_nonpos₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by decide)))
  have hd := digit_zero_one_eq_of_norm_sub_le (by rwa [← norm_sub_eq_norm_padicIntPart_sub hfr])
  exact ⟨hfr, hd.1, hd.2⟩

private lemma sriQp_sq_shift_props {p : ℕ} [hp : Fact p.Prime] (y : ℚ_[p]) (z' : ℤ_[p]) :
    let d := z' - (PadicInt.digitShift (p := p))^[2] (padicIntPart y)
    let y' := y + (p : ℚ_[p]) ^ 2 * (d : ℚ_[p])
    ‖y' - y‖ = ((p : ℝ)⁻¹) ^ 2 * ‖d‖ ∧ padicFract y' = padicFract y ∧
      (padicIntPart y').digit 0 = (padicIntPart y).digit 0 ∧
      (padicIntPart y').digit 1 = (padicIntPart y).digit 1 ∧
      (PadicInt.digitShift (p := p))^[2] (padicIntPart y') = z' := by
  intro d y'
  have hcoe : (((p : ℤ_[p]) ^ 2 * d : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ 2 * (d : ℚ_[p]) := by
    push_cast; rfl
  have hy'_eq : padicFract y' = padicFract y ∧
      padicIntPart y' = padicIntPart y + (p : ℤ_[p]) ^ 2 * d := by
    dsimp only [y']; rw [← hcoe, padicFract_add_coe, padicIntPart_add_coe]; exact ⟨rfl, rfl⟩
  have hdig : (padicIntPart y').digit 0 = (padicIntPart y).digit 0 ∧
      (padicIntPart y').digit 1 = (padicIntPart y).digit 1 := by
    rw [hy'_eq.2]
    refine digit_zero_one_eq_of_norm_sub_le (by
      rw [add_sub_cancel_left, norm_mul, norm_pow, PadicInt.norm_p]
      simpa [zpow_neg, zpow_natCast] using mul_le_of_le_one_right
        (pow_nonneg (inv_nonneg.mpr (p_pos_real (p := p)).le) 2) (PadicInt.norm_le_one d))
  refine ⟨by rw [show y' - y = (p : ℚ_[p]) ^ 2 * (d : ℚ_[p]) by simp [y'], norm_mul, norm_pow,
    Padic.norm_p, PadicInt.norm_coe], hy'_eq.1, hdig.1, hdig.2, ?_⟩
  rw [hy'_eq.2, iterate_two_digitShift_add_sq_mul]; simp [d]

private lemma sriQp_pow_add_two_props {p : ℕ} [Fact p.Prime] (y : ℚ_[p]) (m : ℕ) :
    let y₁ := y + (p : ℚ_[p]) ^ (m + 2)
    ‖y₁ - y‖ = ((p : ℝ)⁻¹) ^ (m + 2) ∧ padicFract y₁ = padicFract y ∧
      (padicIntPart y₁).digit 0 = (padicIntPart y).digit 0 ∧
      (padicIntPart y₁).digit 1 = (padicIntPart y).digit 1 ∧
      (PadicInt.digitShift (p := p))^[2] (padicIntPart y₁) =
        (PadicInt.digitShift (p := p))^[2] (padicIntPart y) + (p : ℤ_[p]) ^ m := by
  intro y₁; let pPow : ℤ_[p] := (p : ℤ_[p]) ^ (m + 2)
  have hy₁_eq : padicFract y₁ = padicFract y ∧ padicIntPart y₁ = padicIntPart y + pPow := by
    have hcoe : (pPow : ℚ_[p]) = (p : ℚ_[p]) ^ (m + 2) := by push_cast [pPow]; rfl
    dsimp only [y₁]; rw [← hcoe, padicFract_add_coe, padicIntPart_add_coe]; exact ⟨rfl, rfl⟩
  have hdig : (padicIntPart y₁).digit 0 = (padicIntPart y).digit 0 ∧
      (padicIntPart y₁).digit 1 = (padicIntPart y).digit 1 := by
    rw [hy₁_eq.2]; refine digit_zero_one_eq_of_norm_sub_le (by
      rw [add_sub_cancel_left, norm_pow, PadicInt.norm_p]; exact inv_p_pow_add_two_le m)
  refine ⟨by rw [show y₁ - y = (p : ℚ_[p]) ^ (m + 2) by simp [y₁], norm_pow, Padic.norm_p],
    hy₁_eq.1, hdig.1, hdig.2, ?_⟩
  rw [hy₁_eq.2, show pPow = (p : ℤ_[p]) ^ 2 * (p : ℤ_[p]) ^ m by dsimp [pPow]; ring]
  exact iterate_two_digitShift_add_sq_mul _ _

private lemma continuous_sriMapQp {p : ℕ} [hp : Fact p.Prime] {ζ : ℤ_[p] → ℤ_[p]}
    (hζ : Continuous ζ) : Continuous (sriMapQp ζ) := by
  rw [continuous_iff_continuousAt]; intro y
  have hnhds : Metric.closedBall y ((p : ℝ) ^ (-(2 : ℤ))) ∈ 𝓝 y :=
    (IsUltrametricDist.isOpen_closedBall y
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))).mem_nhds
      (Metric.mem_closedBall_self (zpow_pos p_pos_real _).le)
  have hsh : Continuous fun u : ℚ_[p] ↦
      ((PadicInt.digitShift (p := p))^[2] (padicIntPart u) : ℚ_[p]) :=
    continuous_subtype_val.comp ((PadicInt.continuous_digitShift.iterate 2).comp
      continuous_padicIntPart)
  by_cases h1 : (padicIntPart y).digit 1 = 1
  · let g : ℚ_[p] → ℚ_[p] := fun u ↦ (p : ℚ_[p])⁻¹ *
      (padicFract u + ((padicIntPart y).digit 0 : ℚ_[p])) +
      ((PadicInt.digitShift (p := p))^[2] (padicIntPart u) : ℚ_[p])
    have hg : Continuous g :=
      (continuous_const.mul (continuous_padicFract.add continuous_const)).add hsh
    refine hg.continuousAt.congr (EventuallyEq.symm ?_)
    filter_upwards [hnhds] with u hu
    have hloc := sriQp_local y u (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
    dsimp only [sriMapQp, g]; rw [ite_eq_left (hloc.2.2.trans h1), hloc.2.1]
  · by_cases h00 : (padicIntPart y).digit 0 = 0 ∧ (padicIntPart y).digit 1 = 0
    · refine continuousAt_id.congr (EventuallyEq.symm ?_)
      filter_upwards [hnhds] with u hu
      have hloc := sriQp_local y u (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      dsimp only [sriMapQp]; rw [ite_eq_right (hloc.2.2.symm ▸ h1),
        ite_eq_left ⟨hloc.2.1.trans h00.1, hloc.2.2.trans h00.2⟩]; rfl
    · let g : ℚ_[p] → ℚ_[p] := fun u ↦ padicFract u + ((padicIntPart y).digit 0 : ℚ_[p]) +
        ((padicIntPart y).digit 1 : ℚ_[p]) * (p : ℚ_[p]) + (p : ℚ_[p]) ^ 2 *
        ((ζ ((PadicInt.digitShift (p := p))^[2] (padicIntPart u)) : ℤ_[p]) : ℚ_[p])
      have hg : Continuous g :=
        ((continuous_padicFract.add continuous_const).add continuous_const).add
          (continuous_const.mul (continuous_subtype_val.comp (hζ.comp
            ((PadicInt.continuous_digitShift.iterate 2).comp continuous_padicIntPart))))
      refine hg.continuousAt.congr (EventuallyEq.symm ?_)
      filter_upwards [hnhds] with u hu
      have hloc := sriQp_local y u (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu)
      dsimp only [sriMapQp, g]; rw [ite_eq_right (hloc.2.2.symm ▸ h1), ite_eq_right (fun ⟨h0', h1'⟩
        ↦ h00 ⟨hloc.2.1.symm.trans h0', hloc.2.2.symm.trans h1'⟩), hloc.2.1, hloc.2.2]

private lemma isContraction_sriRightInvQp {p : ℕ} [hp : Fact p.Prime] :
    IsContraction (sriRightInvQp (p := p)) := by
  refine isContraction_iff.mpr ⟨(p : ℝ)⁻¹, (inv_pos.mpr p_pos_real).le, inv_p_lt_one,
    fun x y ↦ ?_⟩
  by_cases hfr : padicFract x = padicFract y
  · rw [show sriRightInvQp x - sriRightInvQp y = (p : ℚ_[p]) ^ 2 *
        ((padicIntPart x : ℚ_[p]) - (padicIntPart y : ℚ_[p])) by
        dsimp [sriRightInvQp]; rw [hfr]; ring,
      norm_mul, norm_pow, Padic.norm_p, ← PadicInt.coe_sub, PadicInt.norm_coe,
      ← norm_sub_eq_norm_padicIntPart_sub hfr]
    exact mul_le_mul_of_nonneg_right
      (by rw [sq]; exact mul_le_of_le_one_right (inv_nonneg.mpr p_pos_real.le) inv_p_le_one)
      (norm_nonneg _)
  · rw [show sriRightInvQp x - sriRightInvQp y = (p : ℚ_[p]) * (padicFract x - padicFract y) +
      (p : ℚ_[p]) ^ 2 * ((padicIntPart x : ℚ_[p]) - (padicIntPart y : ℚ_[p])) by
      dsimp [sriRightInvQp]; ring]
    have hgt : 1 < ‖padicFract x - padicFract y‖ := norm_padicFract_sub_gt_one hfr
    have hne0 : padicFract x - padicFract y ≠ 0 := by rintro h0; rw [h0, norm_zero] at hgt; linarith
    have hval : 1 ≤ -(padicFract x - padicFract y).valuation := by
      have hlt : (1 : ℝ) < (p : ℝ) ^ (-(padicFract x - padicFract y).valuation) := by
        rwa [← Padic.norm_eq_zpow_neg_valuation hne0]
      rw [← zpow_zero (p : ℝ)] at hlt
      exact (zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hlt
    have h1_le : 1 ≤ ‖(p : ℚ_[p]) * (padicFract x - padicFract y)‖ := by
      rw [norm_mul, Padic.norm_p]
      calc (1 : ℝ) = (p : ℝ)⁻¹ * p := (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm
        _ ≤ (p : ℝ)⁻¹ * ‖padicFract x - padicFract y‖ := mul_le_mul_of_nonneg_left
          (by rw [Padic.norm_eq_zpow_neg_valuation hne0]
              exact le_trans (by simp)
                (zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) hval))
          (inv_nonneg.mpr p_pos_real.le)
    have h2_le : ‖(p : ℚ_[p]) ^ 2 * ((padicIntPart x : ℚ_[p]) - (padicIntPart y : ℚ_[p]))‖ ≤
        1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, ← PadicInt.coe_sub, PadicInt.norm_coe]
      exact (mul_le_mul (pow_le_one₀ (inv_nonneg.mpr p_pos_real.le) inv_p_le_one)
        (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [max_eq_left (h2_le.trans h1_le), norm_mul, Padic.norm_p,
      norm_sub_eq_norm_padicFract_sub hfr]

private lemma sriMapQp_rightInv {p : ℕ} [hp : Fact p.Prime] (ζ : ℤ_[p] → ℤ_[p]) (x : ℚ_[p]) :
    sriMapQp ζ (sriRightInvQp x) = x := by
  obtain ⟨k, m, hm, hfx⟩ := exists_nat_lt_pow_padicFract x
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rcases k with _ | k'
  · have hfx0 : padicFract x = 0 := by simp [hfx, Nat.lt_one_iff.mp (by simpa using hm)]
    let zR : ℤ_[p] := ((0 : ℕ) : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) +
      (p : ℤ_[p]) ^ 2 * padicIntPart x
    obtain ⟨hfrR, hzipR⟩ := eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp)
      (show sriRightInvQp x = (0 : ℚ_[p]) / (p : ℚ_[p]) ^ 0 + (zR : ℚ_[p]) by
        simp [sriRightInvQp, zR, hfx0])
    have hdp := decomp_two_digits_props hp.out.pos hp.out.one_lt (padicIntPart x)
    dsimp only [sriMapQp]; rw [hzipR, hdp.1, hdp.2.1, hdp.2.2, ite_eq_left rfl, hfrR]
    simp only [Nat.cast_zero, zero_div, zero_add, add_zero, mul_zero]
    conv_rhs => rw [← padicFract_add_padicIntPart x, hfx0, zero_add]
  · let q := m / p ^ k'; let r := m % p ^ k'
    have hmul_fr : (p : ℚ_[p]) * padicFract x =
        (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' + (q : ℚ_[p]) := by
      have hm_eq : m = q * p ^ k' + r := (Nat.div_add_mod' m (p ^ k')).symm
      rw [hfx, show (m : ℚ_[p]) = (q : ℚ_[p]) * (p : ℚ_[p]) ^ k' + (r : ℚ_[p]) by
        exact_mod_cast hm_eq, pow_succ']; field_simp [hpq]; ring
    let zR : ℤ_[p] := (q : ℤ_[p]) + ((1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) +
      (p : ℤ_[p]) ^ 2 * padicIntPart x
    obtain ⟨hfrR, hzipR⟩ := eq_padicFract_and_eq_padicIntPart
      (Nat.mod_lt m (pow_pos hp.out.pos k'))
      (show sriRightInvQp x = (r : ℚ_[p]) / (p : ℚ_[p]) ^ k' + (zR : ℚ_[p]) by
        dsimp [sriRightInvQp]; rw [hmul_fr]; push_cast [zR]; ring)
    have hdp := decomp_two_digits_props (Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hm))
      hp.out.one_lt (padicIntPart x)
    dsimp only [sriMapQp]; rw [hzipR, hdp.1, hdp.2.1, hdp.2.2, ite_eq_left rfl, hfrR, ← hmul_fr,
      inv_mul_cancel_left₀ hpq, padicFract_add_padicIntPart]

private lemma isNowhereLocallyConstant_sriMapQp {p : ℕ} [hp : Fact p.Prime] {ζ : ℤ_[p] → ℤ_[p]}
    (hζ_nlc : IsNowhereLocallyConstant ζ) : IsNowhereLocallyConstant (sriMapQp ζ) := by
  simp only [isNowhereLocallyConstant_iff, isLocallyConstantAt_iff]
  rintro y ⟨r, hr, c, hc⟩; obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr
  obtain ⟨hdist_u, hfr_u, hd0_u, hd1_u, hsh_u⟩ := sriQp_pow_add_two_props y k
  have hu_ball : y + (p : ℚ_[p]) ^ (k + 2) ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, hdist_u]
    exact (inv_p_pow_le (Nat.le_add_right k 2)).trans_lt
      (by simpa [zpow_neg, zpow_natCast] using hk)
  have hfy_eq := (hc _ hu_ball).trans (hc y (Metric.mem_ball_self hr)).symm
  by_cases h1 : (padicIntPart y).digit 1 = 1
  · dsimp only [sriMapQp] at hfy_eq
    rw [ite_eq_left (hd1_u.trans h1), ite_eq_left h1, hfr_u, hd0_u, hsh_u,
      PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast] at hfy_eq
    exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (by linear_combination hfy_eq : (p : ℚ_[p]) ^ k = 0)
  · by_cases h00 : (padicIntPart y).digit 0 = 0 ∧ (padicIntPart y).digit 1 = 0
    · dsimp only [sriMapQp] at hfy_eq
      rw [ite_eq_right (hd1_u.symm ▸ h1), ite_eq_left ⟨hd0_u.trans h00.1, hd1_u.trans h00.2⟩,
        ite_eq_right h1, ite_eq_left h00] at hfy_eq
      exact pow_ne_zero (k + 2) (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_eq_left.mp hfy_eq)
    · refine isNowhereLocallyConstant_iff.mp hζ_nlc
        ((PadicInt.digitShift (p := p))^[2] (padicIntPart y))
        (isLocallyConstantAt_iff.mpr ⟨r * (p : ℝ) ^ 2, mul_pos hr (pow_pos p_pos_real 2),
          ζ ((PadicInt.digitShift (p := p))^[2] (padicIntPart y)), fun z' hz' ↦ ?_⟩)
      obtain ⟨hdist', hfr', hd0', hd1', hsh'⟩ := sriQp_sq_shift_props y z'
      have hy'_ball : y + (p : ℚ_[p]) ^ 2 *
          ((z' - (PadicInt.digitShift (p := p))^[2] (padicIntPart y) : ℤ_[p]) : ℚ_[p]) ∈
          Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢; rw [hdist']
        exact inv_sq_mul_lt_of_lt_mul_sq hz'
      have hfy' := (hc _ hy'_ball).trans (hc y (Metric.mem_ball_self hr)).symm
      dsimp only [sriMapQp] at hfy'
      rw [ite_eq_right (hd1'.symm ▸ h1),
        ite_eq_right (fun ⟨h0', h1'⟩ ↦ h00 ⟨hd0'.symm.trans h0', hd1'.symm.trans h1'⟩),
        ite_eq_right h1, ite_eq_right h00, hfr', hd0', hd1', hsh'] at hfy'
      exact Subtype.coe_injective (mul_left_cancel₀
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (by linear_combination hfy'))

/-- On $\mathbb{Q}_p$, there exists a continuous self-map admitting a contractive right inverse
that is neither shadowing, nor Lipschitz structurally stable, nor topologically stable. -/
theorem exists_rightInverse_contraction_not_shadowing_not_stable_padic {p : ℕ}
    [hp : Fact p.Prime] :
    ∃ f : ℚ_[p] → ℚ_[p], Continuous f ∧
      (∃ R : ℚ_[p] → ℚ_[p], IsContraction R ∧ ∀ x, f (R x) = x) ∧
      ¬ HasShadowing f ∧ ¬ IsLipschitzStructurallyStable f ∧ ¬ IsTopologicallyStable f := by
  obtain ⟨ζ, hζ_cont, hζ_nlc, hζ_nshad, hζ_nfix⟩ := exists_nonshadowing_nlc_padicInt (p := p)
  let emb : ℤ_[p] → ℚ_[p] := fun z ↦ 1 + (p : ℚ_[p]) ^ 2 * (z : ℚ_[p])
  have hemb_decomp : ∀ z, padicFract (emb z) = 0 ∧ (padicIntPart (emb z)).digit 0 = 1 ∧
      (padicIntPart (emb z)).digit 1 = 0 ∧
      (PadicInt.digitShift (p := p))^[2] (padicIntPart (emb z)) = z := fun z ↦ by
    let zInt : ℤ_[p] := ((1 : ℕ) : ℤ_[p]) + ((0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) + (p : ℤ_[p]) ^ 2 * z
    obtain ⟨hfr, hzip⟩ := eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp)
      (show emb z = (0 : ℚ_[p]) / (p : ℚ_[p]) ^ 0 + (zInt : ℚ_[p]) by simp [emb, zInt])
    have hdp := decomp_two_digits_props hp.out.one_lt hp.out.pos z
    exact ⟨by simpa using hfr, by rw [hzip]; exact hdp.1, by rw [hzip]; exact hdp.2.1,
      by rw [hzip]; exact hdp.2.2⟩
  have hf_nshad : ¬ HasShadowing (sriMapQp ζ) :=
    not_hasShadowing_of_sq_lift emb (fun w ↦ (PadicInt.digitShift (p := p))^[2] (padicIntPart w))
      hζ_nshad
      (fun z ↦ by
        obtain ⟨hfr, hd0, hd1, hsh⟩ := hemb_decomp z; dsimp only [sriMapQp]
        rw [hfr, hd0, hd1, hsh, ite_eq_right zero_ne_one, ite_eq_right (fun h ↦ one_ne_zero h.1)]
        dsimp [emb]; norm_num)
      (fun z₁ z₂ ↦ by
        rw [show emb z₁ - emb z₂ = (p : ℚ_[p]) ^ 2 * ((z₁ - z₂ : ℤ_[p]) : ℚ_[p]) by
          dsimp [emb]; ring, norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe])
      (fun w z hw ↦ by
        have hloc := sriQp_local (emb z) w (by rwa [norm_sub_rev])
        obtain ⟨hfr, hd0, hd1, _⟩ := hemb_decomp z
        have hw_fr : padicFract w = 0 := hloc.1.trans hfr
        have hw_d0 : (padicIntPart w).digit 0 = 1 := hloc.2.1.trans hd0
        have hw_d1 : (padicIntPart w).digit 1 = 0 := hloc.2.2.trans hd1
        refine ⟨?_, ?_⟩
        · have hw_sum := padicFract_add_padicIntPart w; rw [hw_fr, zero_add] at hw_sum
          have hw_eq : w = 1 + (p : ℚ_[p]) ^ 2 *
              (((PadicInt.digitShift (p := p))^[2] (padicIntPart w) : ℤ_[p]) : ℚ_[p]) := by
            conv_lhs => rw [← hw_sum, eq_digit_decomp_two (padicIntPart w), hw_d0, hw_d1]
            push_cast; ring
          conv_rhs => arg 1; arg 2; rw [hw_eq]
          rw [show emb z - (1 + (p : ℚ_[p]) ^ 2 *
            (((PadicInt.digitShift (p := p))^[2] (padicIntPart w) : ℤ_[p]) : ℚ_[p])) =
            (p : ℚ_[p]) ^ 2 * ((z - (PadicInt.digitShift (p := p))^[2] (padicIntPart w) :
              ℤ_[p]) : ℚ_[p]) by dsimp [emb]; ring,
            norm_mul, norm_pow, Padic.norm_p, PadicInt.norm_coe, mul_comm]
        · have hfn : sriMapQp ζ w = (((((1 : ℕ) : ℤ_[p]) + ((0 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) +
              (p : ℤ_[p]) ^ 2 * ζ ((PadicInt.digitShift (p := p))^[2] (padicIntPart w))) :
              ℤ_[p]) : ℚ_[p]) := by
            dsimp only [sriMapQp]; rw [hw_fr, hw_d0, hw_d1, ite_eq_right zero_ne_one,
              ite_eq_right (fun h ↦ one_ne_zero h.1)]; push_cast; ring
          rw [hfn, padicIntPart_coe]
          exact (decomp_two_digits_props hp.out.one_lt hp.out.pos _).2.2)
  let U₀ : Set ℚ_[p] := { u | (padicIntPart u).digit 0 = 0 ∧ (padicIntPart u).digit 1 = 0 }
  have hU₀_open : IsOpen U₀ := Metric.isOpen_iff.mpr fun u hu ↦
    ⟨(p : ℝ) ^ (-(2 : ℤ)), zpow_pos p_pos_real _, fun v hv ↦ by
      have hloc := sriQp_local u v (Metric.mem_ball.mp hv).le
      exact ⟨hloc.2.1.trans hu.1, hloc.2.2.trans hu.2⟩⟩
  let φ_fn : ∀ δ : ℝ, 0 < δ → ℚ_[p] → ℚ_[p] := fun δ hδ y ↦
    if (padicIntPart y).digit 0 = 0 ∧ (padicIntPart y).digit 1 = 0 then
      (p : ℚ_[p]) ^ ((PadicInt.exists_pow_neg_lt p hδ).choose + 2) else 0
  have hf_nlss : ¬ IsLipschitzStructurallyStable (sriMapQp ζ) := by
    refine not_isLipschitzStructurallyStable_of_fix_open hU₀_open ⟨0, by
      change (padicIntPart (0 : ℚ_[p])).digit 0 = 0 ∧ (padicIntPart (0 : ℚ_[p])).digit 1 = 0
      rw [show (0 : ℚ_[p]) = ((0 : ℤ_[p]) : ℚ_[p]) by rfl, padicIntPart_coe,
        PadicInt.zero_digit, PadicInt.zero_digit]; exact ⟨rfl, rfl⟩⟩
      (fun u hu ↦ by
        have hu0 : (padicIntPart u).digit 0 = 0 := hu.1
        have hu1 : (padicIntPart u).digit 1 = 0 := hu.2
        dsimp only [sriMapQp]
        rw [ite_eq_right (by rw [hu1]; exact zero_ne_one), ite_eq_left ⟨hu0, hu1⟩])
      φ_fn (fun δ hδ ↦ ?_) (fun δ hδ y₀ r hr ↦ ?_)
    · let k := (PadicInt.exists_pow_neg_lt p hδ).choose
      have hk := (PadicInt.exists_pow_neg_lt p hδ).choose_spec
      have hpow_le : (p : ℝ)⁻¹ ^ (k + 1) ≤ δ :=
        (inv_p_pow_le (Nat.le_succ k)).trans (by simpa [k, zpow_neg, zpow_natCast] using hk.le)
      have hbd : ∀ x, ‖φ_fn δ hδ x‖ ≤ (p : ℝ)⁻¹ ^ (k + 2) := fun x ↦ by
        dsimp only [φ_fn]; split_ifs
        · rw [norm_pow, Padic.norm_p]
        · rw [norm_zero]; exact (pow_pos (inv_pos.mpr p_pos_real) _).le
      refine isDeltaLipschitz_iff.mpr ⟨fun x y ↦ ?_, fun x ↦
        (hbd x).trans ((inv_p_pow_le (Nat.le_succ (k + 1))).trans hpow_le)⟩
      by_cases hxy : ((padicIntPart x).digit 0 = 0 ∧ (padicIntPart x).digit 1 = 0) ↔
          ((padicIntPart y).digit 0 = 0 ∧ (padicIntPart y).digit 1 = 0)
      · have h0 : φ_fn δ hδ x = φ_fn δ hδ y := by
          dsimp only [φ_fn]
          by_cases hx : (padicIntPart x).digit 0 = 0 ∧ (padicIntPart x).digit 1 = 0
          · rw [ite_eq_left hx, ite_eq_left (hxy.mp hx)]
          · rw [ite_eq_right hx, ite_eq_right (hxy.not.mp hx)]
        rw [h0, sub_self, norm_zero]; exact mul_nonneg hδ.le (norm_nonneg _)
      · have hgt : (p : ℝ) ^ (-(2 : ℤ)) < ‖x - y‖ := by
          by_contra! hle; have hloc := sriQp_local x y (by rwa [norm_sub_rev] at hle)
          exact hxy (by simp [hloc.2.1, hloc.2.2])
        calc ‖φ_fn δ hδ x - φ_fn δ hδ y‖ ≤ max ‖φ_fn δ hδ x‖ ‖φ_fn δ hδ y‖ := by
              rw [sub_eq_add_neg]
              exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
          _ ≤ (p : ℝ)⁻¹ ^ (k + 2) := max_le (hbd x) (hbd y)
          _ = (p : ℝ)⁻¹ ^ (k + 1) * (p : ℝ)⁻¹ := by rw [pow_succ]
          _ ≤ δ * ‖x - y‖ := mul_le_mul hpow_le (inv_p_le_norm_of_gt_zpow_neg_two hgt)
              (inv_nonneg.mpr p_pos_real.le) hδ.le
    · by_cases h1 : (padicIntPart y₀).digit 1 = 1
      · obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hr
        obtain ⟨hdist₁, hfr₁, hd0₁, hd1₁, hsh₁⟩ := sriQp_pow_add_two_props y₀ m
        have hy₁_ball : y₀ + (p : ℚ_[p]) ^ (m + 2) ∈ Metric.ball y₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, hdist₁]
          exact (inv_p_pow_le (Nat.le_add_right m 2)).trans_lt
            (by simpa [zpow_neg, zpow_natCast] using hm)
        by_cases hfy₀ : sriMapQp ζ y₀ + φ_fn δ hδ y₀ = y₀
        · refine ⟨_, hy₁_ball, fun hfy₁ ↦ ?_⟩
          dsimp only [sriMapQp, φ_fn] at hfy₀ hfy₁
          rw [ite_eq_left h1, ite_eq_right (fun h00 ↦ one_ne_zero (h1.symm.trans h00.2)), add_zero]
            at hfy₀
          rw [ite_eq_left (hd1₁.trans h1), ite_eq_right (fun h00 ↦ one_ne_zero
            ((hd1₁.trans h1).symm.trans h00.2)), add_zero, hfr₁, hd0₁, hsh₁, PadicInt.coe_add,
            PadicInt.coe_pow, PadicInt.coe_natCast, ← add_assoc, hfy₀] at hfy₁
          have hnorm_eq := congrArg norm (show (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (m + 2) by
            linear_combination hfy₁)
          simp only [norm_pow, Padic.norm_p] at hnorm_eq
          exact (inv_p_pow_lt (p := p) (by omega : m < m + 2)).ne' hnorm_eq
        · exact ⟨y₀, Metric.mem_ball_self hr, hfy₀⟩
      · by_cases h00 : (padicIntPart y₀).digit 0 = 0 ∧ (padicIntPart y₀).digit 1 = 0
        · refine ⟨y₀, Metric.mem_ball_self hr, fun hfy₀ ↦ ?_⟩
          dsimp only [sriMapQp, φ_fn] at hfy₀
          rw [ite_eq_right h1, ite_eq_left h00, ite_eq_left h00, add_eq_left] at hfy₀
          exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hfy₀
        · obtain ⟨w', hw'_ball, hw'_nfix⟩ := hζ_nfix ((PadicInt.digitShift (p := p))^[2]
            (padicIntPart y₀)) (min r ((p : ℝ) ^ (-(2 : ℤ))) * (p : ℝ) ^ 2)
            (mul_pos (lt_min hr (zpow_pos p_pos_real _)) (pow_pos p_pos_real 2))
          obtain ⟨hdist₁, hfr₁, hd0₁, hd1₁, hsh₁⟩ := sriQp_sq_shift_props y₀ w'
          let y₁ := y₀ + (p : ℚ_[p]) ^ 2 *
            ((w' - (PadicInt.digitShift (p := p))^[2] (padicIntPart y₀) : ℤ_[p]) : ℚ_[p])
          have hy₁_ball : y₁ ∈ Metric.ball y₀ r := by
            rw [Metric.mem_ball, dist_eq_norm] at hw'_ball ⊢; rw [hdist₁]
            exact (inv_sq_mul_lt_of_lt_mul_sq hw'_ball).trans_le (min_le_left _ _)
          refine ⟨y₁, hy₁_ball, fun hfy₁ ↦ ?_⟩
          dsimp only [sriMapQp, φ_fn] at hfy₁
          rw [ite_eq_right (hd1₁.symm ▸ h1),
            ite_eq_right (fun ⟨h0', h1'⟩ ↦ h00 ⟨hd0₁.symm.trans h0', hd1₁.symm.trans h1'⟩),
            ite_eq_right (fun ⟨h0', h1'⟩ ↦ h00 ⟨hd0₁.symm.trans h0', hd1₁.symm.trans h1'⟩),
            add_zero, hfr₁, hd0₁, hd1₁, hsh₁] at hfy₁
          have hy₁_decomp : y₁ = padicFract y₀ + ((padicIntPart y₀).digit 0 : ℚ_[p]) +
              ((padicIntPart y₀).digit 1 : ℚ_[p]) * (p : ℚ_[p]) +
              (p : ℚ_[p]) ^ 2 * (w' : ℚ_[p]) := by
            rw [show y₁ = padicFract y₀ + (padicIntPart y₁ : ℚ_[p]) by
              rw [← hfr₁, padicFract_add_padicIntPart]]
            conv_lhs => rw [eq_digit_decomp_two (padicIntPart y₁), hd0₁, hd1₁, hsh₁]
            push_cast; ring
          rw [hy₁_decomp] at hfy₁
          exact hw'_nfix (Subtype.coe_injective (mul_left_cancel₀
            (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (by linear_combination hfy₁)))
  exact ⟨sriMapQp ζ, continuous_sriMapQp hζ_cont,
    ⟨sriRightInvQp, isContraction_sriRightInvQp, sriMapQp_rightInv ζ⟩, hf_nshad, hf_nlss,
    fun hts ↦ hf_nshad (hasShadowing_of_continuous_isTopologicallyStable_isNowhereLocallyConstant
      (continuous_sriMapQp hζ_cont) hts (isNowhereLocallyConstant_sriMapQp hζ_nlc))⟩

/-- Counterexample showing that $\tilde{R}_a(x) = a p^{u_p(x)} + p^2 x$ ($u_p(x) \le -1$) in the
attempted $\mathbb{Q}_p$ single-right-inverse construction is not a contraction on $\mathbb{Q}_p$:
$\|\tilde{R}_a(p^{-1}) - \tilde{R}_a(0)\|_p = p = \|p^{-1} - 0\|_p$. -/
theorem paper_tildeR_not_contraction_padic {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha1 : 1 ≤ a)
    (hap : a < p) :
    let tildeR : ℚ_[p] → ℚ_[p] := fun x ↦
      if 0 ≤ x.valuation then (a : ℚ_[p]) + (p : ℚ_[p]) ^ 2 * x
      else (a : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation + (p : ℚ_[p]) ^ 2 * x
    ‖tildeR (p : ℚ_[p])⁻¹ - tildeR 0‖ = ‖(p : ℚ_[p])⁻¹ - 0‖ ∧ ¬ IsContraction tildeR := by
  intro tildeR
  have hval_inv : ((p : ℚ_[p])⁻¹).valuation = -1 := by rw [Padic.valuation_inv, Padic.valuation_p]
  have h0_val : (0 : ℚ_[p]).valuation = 0 := Padic.valuation_zero
  have hR_inv : tildeR (p : ℚ_[p])⁻¹ = (a : ℚ_[p]) * (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) := by
    have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    dsimp only [tildeR]; rw [ite_eq_right (by omega), hval_inv, zpow_neg_one]; field_simp [hpq]
  have hR_0 : tildeR 0 = (a : ℚ_[p]) := by
    dsimp only [tildeR]; rw [ite_eq_left (by omega), mul_zero, add_zero]
  have ha_norm : ‖(a : ℚ_[p])‖ = 1 := by
    simpa [PadicInt.norm_coe] using PadicInt.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hap))
  have h1_norm : ‖(a : ℚ_[p]) * (p : ℚ_[p])⁻¹‖ = p := by
    rw [norm_mul, ha_norm, one_mul, norm_inv, Padic.norm_p, inv_inv]
  have h2_norm : ‖(p : ℚ_[p]) - (a : ℚ_[p])‖ < p := by
    have hle : ‖(p : ℚ_[p]) - (a : ℚ_[p])‖ ≤ max ‖(p : ℚ_[p])‖ ‖(a : ℚ_[p])‖ := by
      simpa [sub_eq_add_neg, norm_neg] using
        IsUltrametricDist.norm_add_le_max (p : ℚ_[p]) (-(a : ℚ_[p]))
    rw [Padic.norm_p, ha_norm] at hle
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    exact hle.trans_lt (max_lt (by linarith [inv_p_le_one (p := p)]) (by linarith))
  have heq : ‖tildeR (p : ℚ_[p])⁻¹ - tildeR 0‖ = p := by
    rw [hR_inv, hR_0, show (a : ℚ_[p]) * (p : ℚ_[p])⁻¹ + (p : ℚ_[p]) - (a : ℚ_[p]) =
      (a : ℚ_[p]) * (p : ℚ_[p])⁻¹ + ((p : ℚ_[p]) - (a : ℚ_[p])) by ring,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1_norm]; exact h2_norm.ne'),
      h1_norm, max_eq_left h2_norm.le]
  have hdiff : ‖(p : ℚ_[p])⁻¹ - 0‖ = p := by rw [sub_zero, norm_inv, Padic.norm_p, inv_inv]
  refine ⟨heq.trans hdiff.symm, fun hc ↦ ?_⟩
  obtain ⟨c, _, hc1, hle⟩ := isContraction_iff.mp hc
  have hcontr := hle (p : ℚ_[p])⁻¹ 0; rw [heq, hdiff] at hcontr
  have hp_pos : (0 : ℝ) < p := p_pos_real
  nlinarith

end SingleRightInverse

end Dynamics.PadicNonInvertible
