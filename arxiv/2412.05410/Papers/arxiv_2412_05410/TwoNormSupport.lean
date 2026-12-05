/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.TwoNorm

/-!
# The Groupoid $2$-Norm and Open-Support Approximation in $\ell^2(\Sigma; G)$

Formalization of Section 3.1 of Fuller--Karmakar (`arXiv:2412.05410v1`),
*"Fourier coefficients and rapid decay in reduced groupoid C*-algebras"*, under standard Lean
axioms:

1. **Definition 3.1 (`twoNorm`, `L2Section`, `supNorm_le_twoNorm`,
   `compactlySupported_twoNorm_le_reducedNorm`)**:
   The groupoid $2$-norm $\|f\|_2$, the completion $\ell^2(\Sigma; G) \subseteq C_0(\Sigma; G)$,
   and the norm inequalities $\|f\|_\infty \le \|f\|_2 \le \|f\|_r$.
2. **Lemma 3.2 (`fiberTwoNorm_continuous`, `sourceTwoSum_continuous`, `rangeTwoSum_continuous`)**:
   Uniform convergence on $G^{(0)}$ of the fiberwise $\ell^2$-norms of $C_c(\Sigma; G)$
   approximants implies continuity of $x \mapsto \sum_{\gamma \in G_x} |f(\gamma)|^2$,
   $x \mapsto \sum_{\gamma \in G^x} |f(\gamma)|^2$, and
   $x \mapsto \max\{\sum_{\gamma \in G_x} |f(\gamma)|^2,
   \sum_{\gamma \in G^x} |f(\gamma)|^2\}^{1/2}$ on $G^{(0)}$ for every $f \in \ell^2(\Sigma; G)$.
3. **Proposition 3.3 (`l2Section_openSupport_approx`, `l2Section_openSupport_mem_closure`)**:
   Every $f \in \ell^2(\Sigma; G)$ whose open support
   $\mathrm{supp}(f) = \{\gamma : f(\gamma) \ne 0\}$ is contained in an open subset
   $U \subseteq G$ belongs to $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_2}$.
-/

public section

open scoped Topology
open Filter CategoryTheory

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

section TwoNormAndL2Support

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)]

/-- The groupoid $2$-norm $\|f\|_2 = \sup_{x \in G^{(0)}} \max\{\sum_{\gamma \in G_x} |f(\gamma)|^2,
\sum_{\gamma \in G^x} |f(\gamma)|^2\}^{1/2}$ on $C_0(\Sigma; G)$. -/
@[expose] noncomputable def twoNorm (E : Twist G) (f : VanishingAtInfinitySection E) : ℝ :=
  CStarAlgebra.EtaleGroupoid.twoNorm E f

/-- Definitional formula for `twoNorm`. -/
theorem twoNorm_def (E : Twist G) (f : VanishingAtInfinitySection E) :
    twoNorm E f = CStarAlgebra.EtaleGroupoid.twoNorm E f := rfl

/-- The space $\ell^2(\Sigma; G) = \overline{C_c(\Sigma; G)}^{\|\cdot\|_2}
\subseteq C_0(\Sigma; G)$. -/
@[expose] noncomputable def L2Section (E : Twist G) : Set (VanishingAtInfinitySection E) :=
  CStarAlgebra.EtaleGroupoid.L2Section E

/-- Definitional formula for `L2Section`. -/
theorem l2Section_def (E : Twist G) :
    L2Section E = (CStarAlgebra.EtaleGroupoid.L2Section E : Set (VanishingAtInfinitySection E)) :=
  rfl

/-- Inequality $\|f\|_\infty \le \|f\|_2$ for every section with finite $2$-norm. -/
theorem supNorm_le_twoNorm {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : HasFiniteTwoNorm E f) :
    ‖f‖ ≤ twoNorm E f :=
  CStarAlgebra.EtaleGroupoid.supNorm_le_twoNorm hf

variable [IsEtaleGroupoid G]

/-- Inequality $\|g\|_2 \le \|g\|_r$ for compactly supported sections $g \in C_c(\Sigma; G)$. -/
theorem compactlySupported_twoNorm_le_reducedNorm [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} (g : CompactlySupportedSection E) :
    twoNorm E g.toVanishingAtInfinitySection ≤ g.reducedNorm := by
  rw [twoNorm_def, ← CompactlySupportedSection.twoNorm_def]
  exact g.twoNorm_le_reducedNorm

/-! ### Continuity of Fiberwise $2$-Norms on $\ell^2(\Sigma; G)$ -/

omit [IsEtaleGroupoid G] in
private lemma continuous_of_l2_uniform_approx
    {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) (Φ : VanishingAtInfinitySection E → G → ℝ)
    (hcont : ∀ g : CompactlySupportedSection E, Continuous (Φ g.toVanishingAtInfinitySection))
    (hlip : ∀ g : CompactlySupportedSection E,
      HasFiniteTwoNorm E g.toVanishingAtInfinitySection → ∀ x : G,
        |Φ f x - Φ g.toVanishingAtInfinitySection x| ≤
          CStarAlgebra.EtaleGroupoid.twoNorm E (f - g.toVanishingAtInfinitySection)) :
    Continuous (Φ f) := by
  choose g hg_fin hg_lt using fun n : ℕ ↦
    CStarAlgebra.EtaleGroupoid.L2Section.exists_compactlySupported_twoNorm_lt hf
      (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have hunif : TendstoUniformly
      (fun (n : ℕ) (x : G) ↦ Φ (g n).toVanishingAtInfinitySection x) (Φ f) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x
    rw [Real.dist_eq]
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact (hlip (g n) (hg_fin n) x).trans_lt (lt_of_le_of_lt ((hg_lt n).le.trans hn') hN)
  exact hunif.continuous ((Filter.Eventually.of_forall fun n ↦ hcont (g n)).frequently)

/-- Continuity of $x \mapsto (\sum_{\gamma \in G_x} |f(\gamma)|^2)^{1/2}$ on $G^{(0)}$ for
$f \in \ell^2(\Sigma; G)$ via uniform convergence of $C_c(\Sigma; G)$ approximants. -/
theorem sqrt_sourceTwoSum_continuous [T2Space (Quiver.Total G)]
    {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) :
    Continuous fun x : G ↦ Real.sqrt (sourceTwoSum E f x) :=
  continuous_of_l2_uniform_approx hf (fun u x ↦ Real.sqrt (sourceTwoSum E u x))
    (fun g ↦ (continuous_sourceTwoSum_compact g).sqrt)
    fun _ hg_fin x ↦ abs_sqrt_sourceTwoSum_sub_le
      (CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf) hg_fin x

/-- Continuity of $x \mapsto (\sum_{\gamma \in G^x} |f(\gamma)|^2)^{1/2}$ on $G^{(0)}$ for
$f \in \ell^2(\Sigma; G)$ via uniform convergence of $C_c(\Sigma; G)$ approximants. -/
theorem sqrt_rangeTwoSum_continuous [T2Space (Quiver.Total G)]
    {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) :
    Continuous fun x : G ↦ Real.sqrt (rangeTwoSum E f x) :=
  continuous_of_l2_uniform_approx hf (fun u x ↦ Real.sqrt (rangeTwoSum E u x))
    (fun g ↦ (continuous_rangeTwoSum_compact g).sqrt)
    fun _ hg_fin x ↦ abs_sqrt_rangeTwoSum_sub_le
      (CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf) hg_fin x

/-- Continuity of $x \mapsto \sum_{\gamma \in G_x} |f(\gamma)|^2$ on $G^{(0)}$ for every
$f \in \ell^2(\Sigma; G)$. -/
theorem sourceTwoSum_continuous [T2Space (Quiver.Total G)]
    {E : Twist G} {f : VanishingAtInfinitySection E} (hf : f ∈ L2Section E) :
    Continuous (sourceTwoSum E f) := by
  have heq : sourceTwoSum E f = fun x ↦ (Real.sqrt (sourceTwoSum E f x)) ^ 2 :=
    funext fun x ↦ (Real.sq_sqrt (sourceTwoSum_nonneg E f x)).symm
  rw [heq]
  exact (sqrt_sourceTwoSum_continuous hf).pow 2

/-- Continuity of $x \mapsto \sum_{\gamma \in G^x} |f(\gamma)|^2$ on $G^{(0)}$ for every
$f \in \ell^2(\Sigma; G)$. -/
theorem rangeTwoSum_continuous [T2Space (Quiver.Total G)]
    {E : Twist G} {f : VanishingAtInfinitySection E} (hf : f ∈ L2Section E) :
    Continuous (rangeTwoSum E f) := by
  have heq : rangeTwoSum E f = fun x ↦ (Real.sqrt (rangeTwoSum E f x)) ^ 2 :=
    funext fun x ↦ (Real.sq_sqrt (rangeTwoSum_nonneg E f x)).symm
  rw [heq]
  exact (sqrt_rangeTwoSum_continuous hf).pow 2

/-- Continuity of $x \mapsto \max\{\sum_{\gamma \in G_x} |f(\gamma)|^2,
\sum_{\gamma \in G^x} |f(\gamma)|^2\}^{1/2}$ on $G^{(0)}$ for every $f \in \ell^2(\Sigma; G)$. -/
theorem fiberTwoNorm_continuous [T2Space (Quiver.Total G)]
    {E : Twist G} {f : VanishingAtInfinitySection E} (hf : f ∈ L2Section E) :
    Continuous (fiberTwoNorm E f) :=
  continuous_of_l2_uniform_approx hf (fiberTwoNorm E) continuous_fiberTwoNorm_compact
    fun _ hg_fin x ↦ abs_fiberTwoNorm_sub_le
      (CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf) hg_fin x

/-! ### Open-Support Approximation in $\ell^2(\Sigma; G)$ -/

omit [Category G] [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [IsEtaleGroupoid G] in
private lemma exists_pairwiseDisjoint_open_finset {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Finset X) :
    ∃ O : X → Set X, ∀ x ∈ S, IsOpen (O x) ∧ x ∈ O x ∧ ∀ y ∈ S, y ≠ x → Disjoint (O x) (O y) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, fun _ h ↦ by simp at h⟩
  | @insert x₀ S' hx₀ ih =>
    obtain ⟨O', hO'⟩ := ih
    have hsep : ∀ y : S', ∃ U W : Set X,
        IsOpen U ∧ IsOpen W ∧ x₀ ∈ U ∧ y.1 ∈ W ∧ Disjoint U W := fun y ↦
      t2_separation fun h ↦ hx₀ (h ▸ y.2)
    choose U W hUo hWo hx₀U hyW hUW using hsep
    refine ⟨fun x ↦ if x = x₀ then ⋂ y : S', U y
      else if h : x ∈ S' then O' x ∩ W ⟨x, h⟩ else ∅, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS'
    · simp only [↓reduceIte]
      refine ⟨isOpen_iInter_of_finite hUo, Set.mem_iInter.mpr hx₀U, fun y hy hne ↦ ?_⟩
      have hyS' : y ∈ S' := (Finset.mem_insert.mp hy).resolve_left hne
      simp only [hne, ↓reduceIte, dite_eq_left hyS']
      exact (hUW ⟨y, hyS'⟩).mono (Set.iInter_subset U ⟨y, hyS'⟩) Set.inter_subset_right
    · have hne₀ : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hxS')
      simp only [hne₀, ↓reduceIte, dite_eq_left hxS']
      obtain ⟨hOx, hxO', hdisj'⟩ := hO' x hxS'
      refine ⟨hOx.inter (hWo ⟨x, hxS'⟩), ⟨hxO', hyW ⟨x, hxS'⟩⟩, fun y hy hne ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hyS'
      · simp only [↓reduceIte]
        exact (hUW ⟨x, hxS'⟩).symm.mono Set.inter_subset_right (Set.iInter_subset U ⟨x, hxS'⟩)
      · have hyne₀ : y ≠ x₀ := fun h ↦ hx₀ (h ▸ hyS')
        simp only [hyne₀, ↓reduceIte, dite_eq_left hyS']
        exact (hdisj' y hyS' hne).mono Set.inter_subset_left Set.inter_subset_left

private lemma exists_source_tail_lt_of_openSupport [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E f.toFun ⊆ U) (x : G) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Set G) (K : Set (Quiver.Total G)),
      IsOpen V ∧ x ∈ V ∧ IsCompact K ∧ K ⊆ U ∧
        ∀ y ∈ V, ∀ u : Quiver.Total G → ℝ,
          (∀ γ, 0 ≤ u γ) → (∀ γ ∈ K, u γ = 0) → (∀ γ, u γ ≤ ‖f γ‖ ^ 2) →
            (∑' ξ : SourceFiber G y, u ξ.1) < η := by
  classical
  have hf_fin : HasFiniteTwoNorm E f :=
    CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf
  have hhas : HasSum (fun ξ : SourceFiber G x ↦ ‖f ξ.1‖ ^ 2) (sourceTwoSum E f x) := by
    rw [sourceTwoSum_def]; exact (hf_fin.1 x).hasSum
  obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp
    (hhas.eventually (Ioo_mem_nhds
      (show sourceTwoSum E f x - η / 3 < sourceTwoSum E f x by linarith)
      (show sourceTwoSum E f x < sourceTwoSum E f x + η / 3 by linarith)))
  have hF₀_lt : sourceTwoSum E f x - η / 3 < ∑ ξ ∈ F₀, ‖f ξ.1‖ ^ 2 := (hF₀ F₀ le_rfl).1
  let F : Finset (SourceFiber G x) := F₀.filter fun ξ ↦ f ξ.1 ≠ 0
  have hF_eq : ∑ ξ ∈ F, ‖f ξ.1‖ ^ 2 = ∑ ξ ∈ F₀, ‖f ξ.1‖ ^ 2 :=
    Finset.sum_subset (Finset.filter_subset _ F₀) fun ξ hξF₀ hξF ↦ by
      have h0 : f ξ.1 = 0 := by simpa [F, hξF₀] using hξF
      simp [h0]
  let S : Finset (Quiver.Total G) := F.image Subtype.val
  have hS_sum : sourceTwoSum E f x - η / 3 < ∑ γ ∈ S, ‖f γ‖ ^ 2 := by
    rwa [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), hF_eq]
  have hS_mem : ∀ γ ∈ S, γ ∈ U ∧ γ.left = x := fun γ hγ ↦ by
    rcases Finset.mem_image.mp hγ with ⟨ξ, hξF, rfl⟩
    exact ⟨hsupp (Finset.mem_filter.mp hξF).2, ξ.2⟩
  obtain ⟨O, hO⟩ := exists_pairwiseDisjoint_open_finset S
  let δ : ℝ := η / (3 * ((S.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hbis : ∀ a : S, ∃ W : Set (Quiver.Total G),
      IsOpenBisection W ∧ a.1 ∈ W ∧ IsCompact (closure W) ∧
        closure W ⊆ U ∩ O a.1 ∩
          (fun σ ↦ ‖f σ‖ ^ 2) ⁻¹' Set.Ioo (‖f a.1‖ ^ 2 - δ) (‖f a.1‖ ^ 2 + δ) := fun a ↦ by
    have hNo : IsOpen (U ∩ O a.1 ∩
        (fun σ ↦ ‖f σ‖ ^ 2) ⁻¹' Set.Ioo (‖f a.1‖ ^ 2 - δ) (‖f a.1‖ ^ 2 + δ)) :=
      (hU.inter (hO a.1 a.2).1).inter (isOpen_Ioo.preimage (continuous_norm_sq_apply f))
    exact exists_compact_closure_isOpenBisection_subset hNo
      ⟨⟨(hS_mem a.1 a.2).1, (hO a.1 a.2).2.1⟩, by linarith, by linarith⟩
  choose W hW_bis haW hW_comp hW_sub using hbis
  let K : Set (Quiver.Total G) := ⋃ a : S, closure (W a)
  let V : Set G := {y : G | sourceTwoSum E f y < sourceTwoSum E f x + η / 3} ∩
    ⋂ a : S, Quiver.Total.left '' W a
  have hxV : x ∈ V := ⟨show sourceTwoSum E f x < sourceTwoSum E f x + η / 3 by linarith,
    Set.mem_iInter.mpr fun a ↦ ⟨a.1, haW a, (hS_mem a.1 a.2).2⟩⟩
  refine ⟨V, K, (isOpen_Iio.preimage (sourceTwoSum_continuous hf)).inter
      (isOpen_iInter_of_finite fun a ↦ (hW_bis a).image_left_isOpen),
    hxV, isCompact_iUnion hW_comp,
    Set.iUnion_subset fun a ↦ (hW_sub a).trans
      (Set.inter_subset_left.trans Set.inter_subset_left),
    fun y hy u hu_nonneg hu_zero hu_le ↦ ?_⟩
  choose σ hσW hσy using fun a : S ↦ (Set.mem_image _ _ _).mp (Set.mem_iInter.mp hy.2 a)
  let emb : S ↪ SourceFiber G y :=
    ⟨fun a ↦ ⟨σ a, hσy a⟩, fun a₁ a₂ h ↦ by
      by_contra hne
      have hval : σ a₁ = σ a₂ := congrArg Subtype.val h
      have h1 : σ a₁ ∈ O a₁.1 := ((hW_sub a₁ (subset_closure (hσW a₁))).1).2
      have h2 : σ a₂ ∈ O a₂.1 := ((hW_sub a₂ (subset_closure (hσW a₂))).1).2
      rw [hval] at h1
      exact Set.disjoint_left.mp
        ((hO a₁.1 a₁.2).2.2 a₂.1 a₂.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))) h1 h2⟩
  let Fy : Finset (SourceFiber G y) := S.attach.map emb
  have hFy_sum : sourceTwoSum E f x - 2 * η / 3 < ∑ ξ ∈ Fy, ‖f ξ.1‖ ^ 2 := by
    have hlow : ∀ a ∈ S.attach, ‖f a.1‖ ^ 2 - δ ≤ ‖f (σ a)‖ ^ 2 := fun a _ ↦
      ((hW_sub a (subset_closure (hσW a))).2).1.le
    have hsum_ge : (∑ γ ∈ S, ‖f γ‖ ^ 2) - (S.card : ℝ) * δ ≤ ∑ ξ ∈ Fy, ‖f ξ.1‖ ^ 2 := by
      rw [Finset.sum_map]
      refine (le_of_eq ?_).trans (Finset.sum_le_sum hlow)
      rw [Finset.sum_sub_distrib, Finset.sum_attach S (fun γ ↦ ‖f γ‖ ^ 2), Finset.sum_const,
        Finset.card_attach, nsmul_eq_mul]
    have hcard_δ : (S.card : ℝ) * δ < η / 3 := by
      dsimp [δ]
      have hpos : (0 : ℝ) < 3 * ((S.card : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
      nlinarith
    linarith
  let t2 : SourceFiber G y → ℝ := fun ξ ↦ if ξ ∈ Fy then ‖f ξ.1‖ ^ 2 else 0
  have hu_sum : Summable fun ξ : SourceFiber G y ↦ u ξ.1 :=
    Summable.of_nonneg_of_le (fun ξ ↦ hu_nonneg ξ.1) (fun ξ ↦ hu_le ξ.1) (hf_fin.1 y)
  have ht2 : Summable t2 := summable_of_ne_finset_zero (s := Fy) fun ξ hξ ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim (hξ h)
  have ht2_eq : ∑' ξ, t2 ξ = ∑ ξ ∈ Fy, ‖f ξ.1‖ ^ 2 :=
    (tsum_eq_sum (s := Fy) fun ξ hξ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hξ h)).trans
      (Finset.sum_congr rfl fun ξ hξ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hξ))
  have hpt : ∀ ξ : SourceFiber G y, u ξ.1 + t2 ξ ≤ ‖f ξ.1‖ ^ 2 := fun ξ ↦ by
    dsimp [t2]
    by_cases hξ : ξ ∈ Fy
    · rcases Finset.mem_map.mp hξ with ⟨a, _, rfl⟩
      have haK : (emb a).1 ∈ K := Set.mem_iUnion.mpr ⟨a, subset_closure (hσW a)⟩
      simp [hξ, hu_zero (emb a).1 haK]
    · simp only [hξ, ↓reduceIte, add_zero]; exact hu_le ξ.1
  have hsum_le : (∑' ξ : SourceFiber G y, u ξ.1) + ∑ ξ ∈ Fy, ‖f ξ.1‖ ^ 2 ≤
      sourceTwoSum E f y := by
    rw [← ht2_eq, ← hu_sum.tsum_add ht2, sourceTwoSum_def]
    exact (hu_sum.add ht2).tsum_le_tsum hpt (hf_fin.1 y)
  have hy_lt : sourceTwoSum E f y < sourceTwoSum E f x + η / 3 := hy.1
  linarith

private lemma exists_range_tail_lt_of_openSupport [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E f.toFun ⊆ U) (x : G) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Set G) (K : Set (Quiver.Total G)),
      IsOpen V ∧ x ∈ V ∧ IsCompact K ∧ K ⊆ U ∧
        ∀ y ∈ V, ∀ u : Quiver.Total G → ℝ,
          (∀ γ, 0 ≤ u γ) → (∀ γ ∈ K, u γ = 0) → (∀ γ, u γ ≤ ‖f γ‖ ^ 2) →
            (∑' α : RangeFiber G y, u α.1) < η := by
  classical
  have hf_fin : HasFiniteTwoNorm E f :=
    CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf
  have hhas : HasSum (fun α : RangeFiber G x ↦ ‖f α.1‖ ^ 2) (rangeTwoSum E f x) := by
    rw [rangeTwoSum_def]; exact (hf_fin.2.1 x).hasSum
  obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp
    (hhas.eventually (Ioo_mem_nhds
      (show rangeTwoSum E f x - η / 3 < rangeTwoSum E f x by linarith)
      (show rangeTwoSum E f x < rangeTwoSum E f x + η / 3 by linarith)))
  have hF₀_lt : rangeTwoSum E f x - η / 3 < ∑ α ∈ F₀, ‖f α.1‖ ^ 2 := (hF₀ F₀ le_rfl).1
  let F : Finset (RangeFiber G x) := F₀.filter fun α ↦ f α.1 ≠ 0
  have hF_eq : ∑ α ∈ F, ‖f α.1‖ ^ 2 = ∑ α ∈ F₀, ‖f α.1‖ ^ 2 :=
    Finset.sum_subset (Finset.filter_subset _ F₀) fun α hαF₀ hαF ↦ by
      have h0 : f α.1 = 0 := by simpa [F, hαF₀] using hαF
      simp [h0]
  let S : Finset (Quiver.Total G) := F.image Subtype.val
  have hS_sum : rangeTwoSum E f x - η / 3 < ∑ γ ∈ S, ‖f γ‖ ^ 2 := by
    rwa [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), hF_eq]
  have hS_mem : ∀ γ ∈ S, γ ∈ U ∧ γ.right = x := fun γ hγ ↦ by
    rcases Finset.mem_image.mp hγ with ⟨α, hαF, rfl⟩
    exact ⟨hsupp (Finset.mem_filter.mp hαF).2, α.2⟩
  obtain ⟨O, hO⟩ := exists_pairwiseDisjoint_open_finset S
  let δ : ℝ := η / (3 * ((S.card : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hbis : ∀ a : S, ∃ W : Set (Quiver.Total G),
      IsOpenBisection W ∧ a.1 ∈ W ∧ IsCompact (closure W) ∧
        closure W ⊆ U ∩ O a.1 ∩
          (fun σ ↦ ‖f σ‖ ^ 2) ⁻¹' Set.Ioo (‖f a.1‖ ^ 2 - δ) (‖f a.1‖ ^ 2 + δ) := fun a ↦ by
    have hNo : IsOpen (U ∩ O a.1 ∩
        (fun σ ↦ ‖f σ‖ ^ 2) ⁻¹' Set.Ioo (‖f a.1‖ ^ 2 - δ) (‖f a.1‖ ^ 2 + δ)) :=
      (hU.inter (hO a.1 a.2).1).inter (isOpen_Ioo.preimage (continuous_norm_sq_apply f))
    exact exists_compact_closure_isOpenBisection_subset hNo
      ⟨⟨(hS_mem a.1 a.2).1, (hO a.1 a.2).2.1⟩, by linarith, by linarith⟩
  choose W hW_bis haW hW_comp hW_sub using hbis
  let K : Set (Quiver.Total G) := ⋃ a : S, closure (W a)
  let V : Set G := {y : G | rangeTwoSum E f y < rangeTwoSum E f x + η / 3} ∩
    ⋂ a : S, Quiver.Total.right '' W a
  have hxV : x ∈ V := ⟨show rangeTwoSum E f x < rangeTwoSum E f x + η / 3 by linarith,
    Set.mem_iInter.mpr fun a ↦ ⟨a.1, haW a, (hS_mem a.1 a.2).2⟩⟩
  refine ⟨V, K, (isOpen_Iio.preimage (rangeTwoSum_continuous hf)).inter
      (isOpen_iInter_of_finite fun a ↦ (hW_bis a).image_right_isOpen),
    hxV, isCompact_iUnion hW_comp,
    Set.iUnion_subset fun a ↦ (hW_sub a).trans
      (Set.inter_subset_left.trans Set.inter_subset_left),
    fun y hy u hu_nonneg hu_zero hu_le ↦ ?_⟩
  choose σ hσW hσy using fun a : S ↦ (Set.mem_image _ _ _).mp (Set.mem_iInter.mp hy.2 a)
  let emb : S ↪ RangeFiber G y :=
    ⟨fun a ↦ ⟨σ a, hσy a⟩, fun a₁ a₂ h ↦ by
      by_contra hne
      have hval : σ a₁ = σ a₂ := congrArg Subtype.val h
      have h1 : σ a₁ ∈ O a₁.1 := ((hW_sub a₁ (subset_closure (hσW a₁))).1).2
      have h2 : σ a₂ ∈ O a₂.1 := ((hW_sub a₂ (subset_closure (hσW a₂))).1).2
      rw [hval] at h1
      exact Set.disjoint_left.mp
        ((hO a₁.1 a₁.2).2.2 a₂.1 a₂.2 (Subtype.coe_ne_coe.mpr (Ne.symm hne))) h1 h2⟩
  let Fy : Finset (RangeFiber G y) := S.attach.map emb
  have hFy_sum : rangeTwoSum E f x - 2 * η / 3 < ∑ α ∈ Fy, ‖f α.1‖ ^ 2 := by
    have hlow : ∀ a ∈ S.attach, ‖f a.1‖ ^ 2 - δ ≤ ‖f (σ a)‖ ^ 2 := fun a _ ↦
      ((hW_sub a (subset_closure (hσW a))).2).1.le
    have hsum_ge : (∑ γ ∈ S, ‖f γ‖ ^ 2) - (S.card : ℝ) * δ ≤ ∑ α ∈ Fy, ‖f α.1‖ ^ 2 := by
      rw [Finset.sum_map]
      refine (le_of_eq ?_).trans (Finset.sum_le_sum hlow)
      rw [Finset.sum_sub_distrib, Finset.sum_attach S (fun γ ↦ ‖f γ‖ ^ 2), Finset.sum_const,
        Finset.card_attach, nsmul_eq_mul]
    have hcard_δ : (S.card : ℝ) * δ < η / 3 := by
      dsimp [δ]
      have hpos : (0 : ℝ) < 3 * ((S.card : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num)]
      nlinarith
    linarith
  let t2 : RangeFiber G y → ℝ := fun α ↦ if α ∈ Fy then ‖f α.1‖ ^ 2 else 0
  have hu_sum : Summable fun α : RangeFiber G y ↦ u α.1 :=
    Summable.of_nonneg_of_le (fun α ↦ hu_nonneg α.1) (fun α ↦ hu_le α.1) (hf_fin.2.1 y)
  have ht2 : Summable t2 := summable_of_ne_finset_zero (s := Fy) fun α hα ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim (hα h)
  have ht2_eq : ∑' α, t2 α = ∑ α ∈ Fy, ‖f α.1‖ ^ 2 :=
    (tsum_eq_sum (s := Fy) fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hα h)).trans
      (Finset.sum_congr rfl fun α hα ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hα))
  have hpt : ∀ α : RangeFiber G y, u α.1 + t2 α ≤ ‖f α.1‖ ^ 2 := fun α ↦ by
    dsimp [t2]
    by_cases hα : α ∈ Fy
    · rcases Finset.mem_map.mp hα with ⟨a, _, rfl⟩
      have haK : (emb a).1 ∈ K := Set.mem_iUnion.mpr ⟨a, subset_closure (hσW a)⟩
      simp [hα, hu_zero (emb a).1 haK]
    · simp only [hα, ↓reduceIte, add_zero]; exact hu_le α.1
  have hsum_le : (∑' α : RangeFiber G y, u α.1) + ∑ α ∈ Fy, ‖f α.1‖ ^ 2 ≤
      rangeTwoSum E f y := by
    rw [← ht2_eq, ← hu_sum.tsum_add ht2, rangeTwoSum_def]
    exact (hu_sum.add ht2).tsum_le_tsum hpt (hf_fin.2.1 y)
  have hy_lt : rangeTwoSum E f y < rangeTwoSum E f x + η / 3 := hy.1
  linarith

omit [IsEtaleGroupoid G] in
private noncomputable def smulCompactlySupportedReal {E : Twist G}
    (χ : CompactlySupportedContinuousMap (Quiver.Total G) ℝ) (f : VanishingAtInfinitySection E) :
    CompactlySupportedSection E where
  toFun γ := (χ γ : ℂ) • f γ
  continuous_toFun := f.continuous_toFun.smul_continuousMap
    ⟨fun γ ↦ (χ γ : ℂ), Complex.continuous_ofReal.comp χ.continuous⟩
  hasCompactSupport_toFun := by
    refine χ.hasCompactSupport.of_isClosed_subset isClosed_closure (closure_mono fun γ hγ ↦ ?_)
    intro h0
    exact hγ (by simp [h0])

/-- Open-support approximation in $\ell^2(\Sigma; G)$: if $f \in \ell^2(\Sigma; G)$ satisfies
$\mathrm{supp}(f) = \{\gamma : f(\gamma) \ne 0\} \subseteq U$ for an open set $U \subseteq G$, then
for every $\varepsilon > 0$ there exists $g \in C_c(\Sigma; G)$ with closed support contained in
$U$ and $\|f - g\|_2 < \varepsilon$. -/
theorem l2Section_openSupport_approx [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} {f : VanishingAtInfinitySection E}
    (hf : f ∈ L2Section E) {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E f.toFun ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : CompactlySupportedSection E,
      sectionSupport E g.toFun ⊆ U ∧ twoNorm E (f - g.toVanishingAtInfinitySection) < ε := by
  classical
  have hf_fin : HasFiniteTwoNorm E f :=
    CStarAlgebra.EtaleGroupoid.L2Section.hasFiniteTwoNorm hf
  let η : ℝ := (ε / 2) ^ 2
  have hη : 0 < η := by positivity
  let C : Set G := {x : G | ε / 2 ≤ fiberTwoNorm E f x}
  have hC_comp : IsCompact C := by
    obtain ⟨g₀, hg₀_fin, hg₀_lt⟩ :=
      CStarAlgebra.EtaleGroupoid.L2Section.exists_compactlySupported_twoNorm_lt hf
        (show 0 < ε / 4 by positivity)
    let K₀ := sectionSupport E g₀.toFun
    let M₀ : Set G := (Quiver.Total.left '' K₀) ∪ (Quiver.Total.right '' K₀)
    have hM₀_comp : IsCompact M₀ :=
      (g₀.hasCompactSupport_toFun.image continuous_source).union
        (g₀.hasCompactSupport_toFun.image continuous_target)
    refine hM₀_comp.of_isClosed_subset
      (isClosed_Ici.preimage (fiberTwoNorm_continuous hf)) fun x hxC ↦ ?_
    by_contra hxM₀
    have hs0 : sourceTwoSum E g₀.toVanishingAtInfinitySection x = 0 := by
      have h0 : ∀ ξ : SourceFiber G x, ‖g₀ ξ.1‖ ^ 2 = 0 := fun ξ ↦ by
        have hg0 : g₀ ξ.1 = 0 := by
          by_contra hne; exact hxM₀ (Or.inl ⟨ξ.1, subset_closure hne, ξ.2⟩)
        simp [hg0]
      simp [sourceTwoSum_def, h0]
    have hr0 : rangeTwoSum E g₀.toVanishingAtInfinitySection x = 0 := by
      have h0 : ∀ α : RangeFiber G x, ‖g₀ α.1‖ ^ 2 = 0 := fun α ↦ by
        have hg0 : g₀ α.1 = 0 := by
          by_contra hne; exact hxM₀ (Or.inr ⟨α.1, subset_closure hne, α.2⟩)
        simp [hg0]
      simp [rangeTwoSum_def, h0]
    have hg₀_fib : fiberTwoNorm E g₀.toVanishingAtInfinitySection x = 0 := by
      simp [fiberTwoNorm_def, hs0, hr0]
    have hlt : fiberTwoNorm E f x < ε / 4 := by
      have habs := abs_fiberTwoNorm_sub_le hf_fin hg₀_fin x
      rw [hg₀_fib, sub_zero, abs_of_nonneg (fiberTwoNorm_nonneg E f x)] at habs
      exact habs.trans_lt hg₀_lt
    have hxC' : ε / 2 ≤ fiberTwoNorm E f x := hxC
    linarith
  have hloc : ∀ x : C, ∃ (V : Set G) (K : Set (Quiver.Total G)),
      IsOpen V ∧ x.1 ∈ V ∧ IsCompact K ∧ K ⊆ U ∧
        (∀ y ∈ V, ∀ u : Quiver.Total G → ℝ,
          (∀ γ, 0 ≤ u γ) → (∀ γ ∈ K, u γ = 0) → (∀ γ, u γ ≤ ‖f γ‖ ^ 2) →
            (∑' ξ : SourceFiber G y, u ξ.1) < η) ∧
        (∀ y ∈ V, ∀ u : Quiver.Total G → ℝ,
          (∀ γ, 0 ≤ u γ) → (∀ γ ∈ K, u γ = 0) → (∀ γ, u γ ≤ ‖f γ‖ ^ 2) →
            (∑' α : RangeFiber G y, u α.1) < η) :=
    fun x ↦ by
      obtain ⟨Vs, Ks, hVso, hxVs, hKsc, hKsU, hVs_tail⟩ :=
        exists_source_tail_lt_of_openSupport hf hU hsupp x.1 hη
      obtain ⟨Vr, Kr, hVro, hxVr, hKrc, hKrU, hVr_tail⟩ :=
        exists_range_tail_lt_of_openSupport hf hU hsupp x.1 hη
      refine ⟨Vs ∩ Vr, Ks ∪ Kr, hVso.inter hVro, ⟨hxVs, hxVr⟩, hKsc.union hKrc,
        Set.union_subset hKsU hKrU,
        fun y hy u hu0 huK hule ↦
          hVs_tail y hy.1 u hu0 (fun γ hγ ↦ huK γ (Or.inl hγ)) hule,
        fun y hy u hu0 huK hule ↦
          hVr_tail y hy.2 u hu0 (fun γ hγ ↦ huK γ (Or.inr hγ)) hule⟩
  choose Vloc Kloc hVo hxV hKc hKU hstail hrtail using hloc
  obtain ⟨t, ht⟩ := hC_comp.elim_finite_subcover Vloc hVo fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  let Lcomp : Set (Quiver.Total G) := ⋃ a ∈ t, Kloc a
  have hL_comp : IsCompact Lcomp := t.isCompact_biUnion fun a _ ↦ hKc a
  have hL_sub_U : Lcomp ⊆ U := Set.iUnion₂_subset fun a _ ↦ hKU a
  obtain ⟨χ, hχ01, hχ_supp, hχ_one, _⟩ :=
    exists_partitionOfUnity_of_isOpen hL_comp (fun _ : Unit ↦ U) (fun _ ↦ hU)
      (fun γ hγ ↦ Set.mem_iUnion.mpr ⟨(), hL_sub_U hγ⟩)
  obtain ⟨g, hg_supp, hdiff⟩ : ∃ g : CompactlySupportedSection E,
      sectionSupport E g.toFun ⊆ U ∧ ∀ γ : Quiver.Total G,
        (f - g.toVanishingAtInfinitySection) γ = ((1 - χ () γ : ℝ) : ℂ) • f γ := by
    refine ⟨smulCompactlySupportedReal (χ ()) f, ?_, fun γ ↦ ?_⟩
    · have hsub : {γ : Quiver.Total G |
          (smulCompactlySupportedReal (χ ()) f).toFun γ ≠ 0} ⊆ Function.support (χ ()) :=
        fun γ hγ h0 ↦ hγ (by change (χ () γ : ℂ) • f γ = 0; simp [h0])
      exact (closure_mono hsub).trans (hχ_supp ())
    · change f γ - (χ () γ : ℂ) • f γ = ((1 - χ () γ : ℝ) : ℂ) • f γ
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  refine ⟨g, hg_supp, ?_⟩
  have hfg_fin : HasFiniteTwoNorm E (f - g.toVanishingAtInfinitySection) :=
    hasFiniteTwoNorm_sub hf_fin g.hasFiniteTwoNorm
  have hu_nonneg : ∀ γ : Quiver.Total G,
      0 ≤ ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2 := fun _ ↦ sq_nonneg _
  have hu_zero : ∀ γ ∈ Lcomp,
      ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2 = 0 := fun γ hγL ↦ by
    have h1 : χ () γ = 1 := by simpa using hχ_one γ hγL
    rw [hdiff γ, h1]; simp
  have hu_le : ∀ γ : Quiver.Total G,
      ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2 ≤ ‖f γ‖ ^ 2 := fun γ ↦ by
    rw [hdiff γ, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h01 := hχ01 () γ
    have habs : |1 - χ () γ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : |1 - χ () γ| ^ 2 ≤ 1 := by
      have := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr habs
      simpa using this
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
  have hfib_le : ∀ y : G, fiberTwoNorm E (f - g.toVanishingAtInfinitySection) y ≤ ε / 2 := by
    intro y
    have hs_le : sourceTwoSum E (f - g.toVanishingAtInfinitySection) y ≤ η := by
      by_cases hyC : y ∈ C
      · obtain ⟨a, hat, hyV⟩ := Set.mem_iUnion₂.mp (ht hyC)
        rw [sourceTwoSum_def]
        exact (hstail a y hyV (fun γ ↦ ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2)
          hu_nonneg (fun γ hγ ↦ hu_zero γ (Set.mem_biUnion hat hγ)) hu_le).le
      · have hy_lt : fiberTwoNorm E f y < ε / 2 := not_le.mp hyC
        have hs_y : (∑' ξ : SourceFiber G y, ‖f ξ.1‖ ^ 2) ≤ η := by
          have hsq := (sq_le_sq₀ (fiberTwoNorm_nonneg E f y) (by positivity)).mpr hy_lt.le
          rw [fiberTwoNorm_def,
            Real.sq_sqrt (le_max_of_le_left (sourceTwoSum_nonneg E f y)), sourceTwoSum_def] at hsq
          exact (le_max_left _ _).trans hsq
        rw [sourceTwoSum_def]
        exact le_trans (Summable.tsum_le_tsum (fun ξ ↦ hu_le ξ.1) (hfg_fin.1 y) (hf_fin.1 y)) hs_y
    have hr_le : rangeTwoSum E (f - g.toVanishingAtInfinitySection) y ≤ η := by
      by_cases hyC : y ∈ C
      · obtain ⟨a, hat, hyV⟩ := Set.mem_iUnion₂.mp (ht hyC)
        rw [rangeTwoSum_def]
        exact (hrtail a y hyV (fun γ ↦ ‖(f - g.toVanishingAtInfinitySection) γ‖ ^ 2)
          hu_nonneg (fun γ hγ ↦ hu_zero γ (Set.mem_biUnion hat hγ)) hu_le).le
      · have hy_lt : fiberTwoNorm E f y < ε / 2 := not_le.mp hyC
        have hr_y : (∑' α : RangeFiber G y, ‖f α.1‖ ^ 2) ≤ η := by
          have hsq := (sq_le_sq₀ (fiberTwoNorm_nonneg E f y) (by positivity)).mpr hy_lt.le
          rw [fiberTwoNorm_def,
            Real.sq_sqrt (le_max_of_le_left (sourceTwoSum_nonneg E f y)), rangeTwoSum_def] at hsq
          exact (le_max_right _ _).trans hsq
        rw [rangeTwoSum_def]
        exact le_trans
          (Summable.tsum_le_tsum (fun α ↦ hu_le α.1) (hfg_fin.2.1 y) (hf_fin.2.1 y)) hr_y
    rw [fiberTwoNorm_def, Real.sqrt_le_iff]
    exact ⟨by positivity, max_le hs_le hr_le⟩
  exact (twoNorm_le_of_forall_fiberTwoNorm_le (by positivity) hfib_le).trans_lt (half_lt_self hε)

/-- Topological closure formulation of open-support approximation in `L2SectionSpace E`: every
$u \in \ell^2(\Sigma; G)$ with `sectionOpenSupport E u.toSection.toFun ⊆ U` belongs to the
$\|\cdot\|_2$-closure of compactly supported sections supported in $U$. -/
theorem l2Section_openSupport_mem_closure [T2Space (Quiver.Total G)]
    [LocallyCompactSpace (Quiver.Total G)] {E : Twist G} (u : L2SectionSpace E)
    {U : Set (Quiver.Total G)} (hU : IsOpen U)
    (hsupp : sectionOpenSupport E u.toSection.toFun ⊆ U) :
    u ∈ closure (CompactlySupportedSection.toL2SectionSpace ''
      {g : CompactlySupportedSection E | sectionSupport E g.toFun ⊆ U}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hgU, hg_lt⟩ := l2Section_openSupport_approx u.mem_l2Section hU hsupp hε
  refine ⟨CompactlySupportedSection.toL2SectionSpace g, ⟨g, hgU, rfl⟩, ?_⟩
  rwa [dist_eq_norm, L2SectionSpace.norm_def, L2SectionSpace.toSection_sub,
    CompactlySupportedSection.toSection_toL2SectionSpace]

end TwoNormAndL2Support

end Papers.arxiv_2412_05410
