module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Petrov, "The Essence of de Rham
   Cohomology", arXiv:2411.06296, https://arxiv.org/abs/2411.06296. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.DeRham.Comparison
public import PaperLib.Geometry.Manifold.DeRham.OpenCoverBootstrap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2411_06296.DeRhamTheoremTools
public import TauCeti.Geometry.Manifold.DeRham.Circle

import Mathlib.Geometry.Manifold.Instances.Real
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# De Rham's Theorem: Four-Part Proof

This module formalizes Theorem 5.4 (de Rham's theorem) and Parts 1–4 of its proof
(`sections/3-de_rham_theorem.tex`, lines 150–340) inside
`namespace Papers.arxiv_2411_06296` under standard Lean axioms, building directly and
non-circularly on `DeRhamTheoremTools`.

## Main declarations

* **Part 1**: `thm_5_4_part1_base_case`, `thm_5_4_part1_two_sets`, `isDeRhamOpen_finset_sup`,
  `thm_5_4_part1_finite_deRham_cover`: any manifold with a finite de Rham cover is de Rham.
* **Part 2**: `thm_5_4_part2_deRham_basis`: any manifold with a de Rham basis is de Rham, via a
  proper exhaustion into compact bands and the two-color even/odd decomposition.
* **Part 3**: `thm_5_4_part3_open_euclidean`, `thm_5_4_part3_open_model`: every open subset of
  `ℝⁿ` (and of any finite-dimensional model space `H`) is de Rham via a convex ball basis.
* **Part 4**: `thm_5_4_part4_manifold`: every Hausdorff, σ-compact, finite-dimensional `C^∞`
  manifold is de Rham via an atlas-chart de Rham basis.
* **Theorem 5.4**: `thm_5_4_de_rham_theorem`, `thm_5_4_de_rham_equiv`,
  `thm_5_4_de_rham_equiv_eq_comparison`, together with witnesses on `Circle` and `ℝⁿ`.

## Source correspondence & errata

- `sections/3-de_rham_theorem.tex`: Theorem 5.4 (lines 154–156)
  and Parts 1–4 of its proof (lines 213–340).
- Typographical note (`3-de_rham_theorem.tex:155, 288, 310-312, 319`): Theorem 5.4 prints
  `nonnegative integer p` for the degree `k`; `A'_m` prints closed brackets on the LHS of `=`
  and strict inequalities on the RHS (`onion.jpg` confirms the open collar); Part 2 alternates
  between `\beta_m` and `B_m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06296

open CategoryTheory Set TopologicalSpace Topology TauCeti Manifold.DeRham
open scoped Manifold ContDiff

section Helpers

private lemma mem_opens_finset_sup {M α : Type*} [TopologicalSpace M]
    (s : Finset α) (f : α → Opens M) (x : M) :
    x ∈ s.sup f ↔ ∃ a ∈ s, x ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih]

private lemma mem_opens_finset_inf {M α : Type*} [TopologicalSpace M]
    (s : Finset α) (f : α → Opens M) (x : M) :
    x ∈ s.inf f ↔ ∀ a ∈ s, x ∈ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih]

private lemma opensMapSubtype_inf_eq {M : Type*} [TopologicalSpace M] (V : Opens M)
    (U₁ U₂ : Opens V) :
    opensMapSubtype V (U₁ ⊓ U₂) = opensMapSubtype V U₁ ⊓ opensMapSubtype V U₂ :=
  SetLike.ext fun _ ↦ by
    simp only [Opens.mem_inf, mem_opensMapSubtype]
    exact ⟨fun ⟨hx, hx₁, hx₂⟩ ↦ ⟨⟨hx, hx₁⟩, ⟨hx, hx₂⟩⟩,
      fun ⟨⟨hx, hx₁⟩, ⟨_, hx₂⟩⟩ ↦ ⟨hx, hx₁, hx₂⟩⟩

private lemma opensMapSubtype_opensComapSubtype_eq {M : Type*} [TopologicalSpace M]
    {W V : Opens M} (hVW : V ≤ W) : opensMapSubtype W (opensComapSubtype W V) = V :=
  SetLike.ext fun _ ↦ by
    simp only [mem_opensMapSubtype, mem_opensComapSubtype]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hx ↦ ⟨hVW hx, hx⟩⟩

private def chartInterDiffeomorph {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (x : M) (W : Opens M) :
    (⟨(chartAt H x).source ∩ (W : Set M),
      (chartAt H x).open_source.inter W.isOpen⟩ : Opens M) ≃ₘ⟮I, I⟯
    (⟨(chartAt H x).target ∩ (chartAt H x).symm ⁻¹' (W : Set M),
      (chartAt H x).isOpen_inter_preimage_symm W.isOpen⟩ : Opens H) where
  toFun u := ⟨chartAt H x u.1, ⟨(chartAt H x).map_source u.2.1,
    by simpa [(chartAt H x).left_inv u.2.1] using u.2.2⟩⟩
  invFun v := ⟨(chartAt H x).symm v.1, ⟨(chartAt H x).map_target v.2.1, v.2.2⟩⟩
  left_inv u := Subtype.ext ((chartAt H x).left_inv u.2.1)
  right_inv v := Subtype.ext ((chartAt H x).right_inv v.2.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_chart (I := I) (x := x)).comp_contMDiff contMDiff_subtype_val fun u ↦ u.2.1
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).mp <|
    (contMDiffOn_chart_symm (I := I) (x := x)).comp_contMDiff contMDiff_subtype_val fun v ↦ v.2.1

end Helpers

/-! ### Part 1: Finite de Rham Covers -/

section Part1

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Part 1 (Base Case, `k = 1`)**: if a singleton cover `{U}` covers `M` and `U` is de Rham,
then `M` is de Rham. -/
theorem thm_5_4_part1_base_case {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U : Opens M) (hU_top : U = ⊤)
    (hU : IsDeRhamOpen I M U) : IsDeRhamManifold I M := by
  rw [← isDeRhamOpen_top_iff, ← hU_top]; exact hU

/-- **Part 1 (Two-Set Case)**: if `M = U ∪ V` and `U`, `V`, and `U ⊓ V` are de Rham, then `M` is
de Rham. -/
theorem thm_5_4_part1_two_sets {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (U V : Opens M) (hUV : U ⊔ V = ⊤)
    (hU : IsDeRhamOpen I M U) (hV : IsDeRhamOpen I M V) (hUV_deRham : IsDeRhamOpen I M (U ⊓ V)) :
    IsDeRhamManifold I M :=
  isDeRhamManifold_of_union I U V hUV hU hV hUV_deRham

private lemma isDeRhamOpen_finset_sup_aux {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] :
    ∀ n : ℕ, ∀ s : Finset (Opens M), s.card ≤ n →
      (∀ t : Finset (Opens M), t.Nonempty → t ⊆ s → IsDeRhamOpen I M (t.inf id)) →
      IsDeRhamOpen I M (s.sup id) := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs _
    have hbot : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst hbot; simpa using isDeRhamOpen_bot I M
  | succ n ih =>
    intro s hs hcov
    rcases s.eq_empty_or_nonempty with rfl | ⟨V, hVs⟩
    · simpa using isDeRhamOpen_bot I M
    · let s' : Finset (Opens M) := s.erase V
      have hs'_card : s'.card ≤ n := by
        have hlt := Finset.card_erase_lt_of_mem hVs
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hs)
      have hU : IsDeRhamOpen I M (s'.sup id) :=
        ih s' hs'_card fun t ht hts ↦ hcov t ht (hts.trans (Finset.erase_subset V s))
      have hV : IsDeRhamOpen I M V := by
        simpa using hcov {V} ⟨V, Finset.mem_singleton_self V⟩
          (Finset.singleton_subset_iff.mpr hVs)
      let sCap : Finset (Opens M) := s'.image (· ⊓ V)
      have hsCap_card : sCap.card ≤ n := (Finset.card_image_le).trans hs'_card
      have hUV : IsDeRhamOpen I M (s'.sup id ⊓ V) := by
        have hsup_eq : s'.sup id ⊓ V = sCap.sup id := SetLike.ext fun x ↦ by
          rw [Opens.mem_inf, mem_opens_finset_sup, mem_opens_finset_sup]
          simp only [id_eq, Finset.mem_image, sCap]
          constructor
          · rintro ⟨⟨W, hW, hxW⟩, hxV⟩
            exact ⟨W ⊓ V, ⟨W, hW, rfl⟩, hxW, hxV⟩
          · rintro ⟨_, ⟨W, hW, rfl⟩, hxW, hxV⟩
            exact ⟨⟨W, hW, hxW⟩, hxV⟩
        rw [hsup_eq]
        refine ih sCap hsCap_card fun t ht htsCap ↦ ?_
        choose f hf_mem hf_eq using fun w (hw : w ∈ t) ↦
          Finset.mem_image.mp (htsCap hw)
        let u : Finset (Opens M) := insert V (t.attach.image fun w ↦ f w.1 w.2)
        have hu_ne : u.Nonempty := Finset.insert_nonempty _ _
        have hu_sub : u ⊆ s := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hVs
          · rcases Finset.mem_image.mp hw with ⟨w', _, rfl⟩
            exact (Finset.erase_subset V s) (hf_mem w'.1 w'.2)
        have hu_inf : u.inf id = t.inf id := SetLike.ext fun x ↦ by
          rw [mem_opens_finset_inf, mem_opens_finset_inf]
          simp only [id_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, u]
          constructor
          · intro h w hwt
            have hxV : x ∈ V := h V (Or.inl rfl)
            have hxf : x ∈ f w hwt := h (f w hwt) (Or.inr ⟨w, hwt, rfl⟩)
            rw [← hf_eq w hwt]
            exact ⟨hxf, hxV⟩
          · rintro h w (rfl | ⟨w', hw', rfl⟩)
            · rcases ht with ⟨w₀, hw₀⟩
              have hxw₀ := h w₀ hw₀
              rw [← hf_eq w₀ hw₀] at hxw₀
              exact hxw₀.2
            · have hxw' := h w' hw'
              rw [← hf_eq w' hw'] at hxw'
              exact hxw'.1
        rw [← hu_inf]
        exact hcov u hu_ne hu_sub
      have hins : insert V s' = s := Finset.insert_erase hVs
      rw [← hins, Finset.sup_insert, id_eq, sup_comm]
      exact isDeRhamOpen_sup I (s'.sup id) V hU hV hUV

/-- **Part 1 (Finite Union of De Rham Opens)**: if every nonempty subset of a `Finset` `s` has a
de Rham intersection, then `s.sup id` is de Rham. -/
theorem isDeRhamOpen_finset_sup {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (s : Finset (Opens M))
    (hcov : ∀ t : Finset (Opens M), t.Nonempty → t ⊆ s → IsDeRhamOpen I M (t.inf id)) :
    IsDeRhamOpen I M (s.sup id) :=
  isDeRhamOpen_finset_sup_aux I s.card s le_rfl hcov

/-- **Part 1 of de Rham's Theorem**: if `M` admits a finite de Rham cover, then `M` is a de Rham
manifold. -/
theorem thm_5_4_part1_finite_deRham_cover {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (C : Set (Opens M)) (hCfin : C.Finite)
    (hC : IsDeRhamCover I M C) : IsDeRhamManifold I M := by
  rw [isDeRhamCover_iff] at hC
  let s : Finset (Opens M) := hCfin.toFinset
  have hsup : s.sup id = ⊤ := by
    rw [← hC.1]
    refine SetLike.ext fun x ↦ ?_
    rw [mem_opens_finset_sup, Opens.mem_iSup]
    simp only [id_eq, Set.Finite.mem_toFinset, Opens.mem_iSup, s]
    exact ⟨fun ⟨U, hUC, hx⟩ ↦ ⟨U, hUC, hx⟩, fun ⟨U, hUC, hx⟩ ↦ ⟨U, hUC, hx⟩⟩
  rw [← isDeRhamOpen_top_iff, ← hsup]
  refine isDeRhamOpen_finset_sup I s fun t ht hts ↦ hC.2 t ht fun U hUt ↦ ?_
  exact hCfin.mem_toFinset.mp (hts hUt)

end Part1

/-! ### Part 2: From a De Rham Basis via Exhaustion -/

section Part2

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Part 2 of de Rham's Theorem**: if `M` has a de Rham basis `B`, then `M` is a de Rham
manifold. Using a smooth proper exhaustion function `f`, compact bands `A_m = f⁻¹([m, m+1])` are
covered by finite subfamilies `B_m ⊆ A'_m = f⁻¹((m - 1/2, m + 3/2))`; each `B_m` and overlap
`B_m ⊓ B_{m+1}` is de Rham by Part 1, hence the even/odd disjoint unions and their intersection
are de Rham by Lemma 5.5, and `M = U ∪ V` is de Rham by Mayer–Vietoris gluing. -/
theorem thm_5_4_part2_deRham_basis {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (B : Set (Opens M))
    (hB : IsDeRhamBasis I M B) : IsDeRhamManifold I M := by
  classical
  obtain ⟨hBasis, hCover⟩ := (isDeRhamBasis_iff I M B).mp hB
  rw [isDeRhamCover_iff] at hCover
  obtain ⟨s, hsB, htop, heven, hodd, hinter, hinter_eq⟩ :=
    exists_even_odd_nat_cover_finite_sup I (M := M) hBasis
  have hs_deRham (m : ℕ) : IsDeRhamOpen I M ((s m).sup id) :=
    isDeRhamOpen_finset_sup I (s m) fun t ht hts ↦
      hCover.2 t ht fun U hUt ↦ hsB m (hts hUt)
  have hinter_deRham (m : ℕ) : IsDeRhamOpen I M ((s m).sup id ⊓ (s (m + 1)).sup id) := by
    let p : Finset (Opens M × Opens M) := s m ×ˢ s (m + 1)
    let r : Finset (Opens M) := p.image fun q ↦ q.1 ⊓ q.2
    have hsup_eq : (s m).sup id ⊓ (s (m + 1)).sup id = r.sup id := SetLike.ext fun x ↦ by
      rw [Opens.mem_inf, mem_opens_finset_sup, mem_opens_finset_sup, mem_opens_finset_sup]
      simp only [id_eq, Finset.mem_image, Finset.mem_product, Prod.exists, r, p]
      constructor
      · rintro ⟨⟨U, hU, hxU⟩, ⟨V, hV, hxV⟩⟩
        exact ⟨U ⊓ V, ⟨U, V, ⟨hU, hV⟩, rfl⟩, hxU, hxV⟩
      · rintro ⟨_, ⟨U, V, ⟨hU, hV⟩, rfl⟩, hxU, hxV⟩
        exact ⟨⟨U, hU, hxU⟩, ⟨V, hV, hxV⟩⟩
    rw [hsup_eq]
    refine isDeRhamOpen_finset_sup I r fun t ht htr ↦ ?_
    have hex : ∀ w ∈ t, ∃ U V, (U ∈ s m ∧ V ∈ s (m + 1)) ∧ U ⊓ V = w := fun w hw ↦ by
      obtain ⟨⟨U, V⟩, hUV, rfl⟩ := Finset.mem_image.mp (htr hw)
      exact ⟨U, V, Finset.mem_product.mp hUV, rfl⟩
    choose g₁ g₂ hg_mem hg_eq using hex
    let u : Finset (Opens M) :=
      (t.attach.image fun w ↦ g₁ w.1 w.2) ∪ (t.attach.image fun w ↦ g₂ w.1 w.2)
    have hu_ne : u.Nonempty := by
      rcases ht with ⟨w₀, hw₀⟩
      exact ⟨g₁ w₀ hw₀, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨w₀, hw₀⟩, Finset.mem_attach _ _, rfl⟩)⟩
    have hu_sub : (↑u : Set (Opens M)) ⊆ B := by
      intro U hU
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hU) with h | h
      · rcases Finset.mem_image.mp h with ⟨w, _, rfl⟩
        exact hsB m (hg_mem w.1 w.2).1
      · rcases Finset.mem_image.mp h with ⟨w, _, rfl⟩
        exact hsB (m + 1) (hg_mem w.1 w.2).2
    have hu_inf : u.inf id = t.inf id := SetLike.ext fun x ↦ by
      rw [mem_opens_finset_inf, mem_opens_finset_inf]
      simp only [id_eq, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, u]
      constructor
      · intro h w hwt
        rw [← hg_eq w hwt]
        exact ⟨h _ (Or.inl ⟨w, hwt, rfl⟩), h _ (Or.inr ⟨w, hwt, rfl⟩)⟩
      · rintro h U (⟨w, hwt, rfl⟩ | ⟨w, hwt, rfl⟩)
        · have hx := h w hwt; rw [← hg_eq w hwt] at hx; exact hx.1
        · have hx := h w hwt; rw [← hg_eq w hwt] at hx; exact hx.2
    rw [← hu_inf]
    exact hCover.2 u hu_ne hu_sub
  let U : Opens M := ⨆ k : ℕ, (s (2 * k)).sup id
  let V : Opens M := ⨆ k : ℕ, (s (2 * k + 1)).sup id
  have hU : IsDeRhamOpen I M U := isDeRhamOpen_iSup_disjoint I _ heven fun k ↦ hs_deRham (2 * k)
  have hV : IsDeRhamOpen I M V := isDeRhamOpen_iSup_disjoint I _ hodd fun k ↦ hs_deRham (2 * k + 1)
  have hUV : IsDeRhamOpen I M (U ⊓ V) := by
    change IsDeRhamOpen I M ((⨆ k : ℕ, (s (2 * k)).sup id) ⊓ (⨆ k : ℕ, (s (2 * k + 1)).sup id))
    rw [hinter_eq]
    exact isDeRhamOpen_iSup_disjoint I _ hinter hinter_deRham
  exact isDeRhamManifold_of_union I U V htop hU hV hUV

end Part2

/-! ### Part 3: Open Subsets of `ℝⁿ` and the Model Space `H` -/

section Part3

/-- **Part 3 of de Rham's Theorem (`ℝⁿ`)**: every open subset `W` of `EuclideanSpace ℝ (Fin n)`
is de Rham, because Euclidean open balls contained in `W` form a basis whose nonempty finite
intersections are convex open subsets (hence de Rham by Lemma 5.6 and Part 2). -/
theorem thm_5_4_part3_open_euclidean (n : ℕ) (W : Opens (EuclideanSpace ℝ (Fin n))) :
    IsDeRhamOpen 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) W := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let I := 𝓘(ℝ, E)
  rw [isDeRhamOpen_iff]
  let _ := sigmaCompactSpace_opens I W
  let B : Set (Opens ↥W) := {U : Opens ↥W |
    ∃ (p : E) (r : ℝ), (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens E) ≤ W ∧
      U = opensComapSubtype W ⟨Metric.ball p r, Metric.isOpen_ball⟩}
  refine thm_5_4_part2_deRham_basis I B ?_
  rw [isDeRhamBasis_iff_isBasis_and_finset_inf]
  refine ⟨?_, fun t ht htb ↦ ?_⟩
  · rw [Opens.isBasis_iff_nbhd]; intro O x hxO
    have hxW : x.1 ∈ (opensMapSubtype W O : Set E) :=
      SetLike.mem_coe.mpr (mem_opensMapSubtype.mpr ⟨x.2, hxO⟩)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (opensMapSubtype W O).isOpen x.1 hxW
    let ballO : Opens E := ⟨Metric.ball x.1 r, Metric.isOpen_ball⟩
    have hball_W : ballO ≤ W := fun y hy ↦ (mem_opensMapSubtype.mp (hball hy)).1
    refine ⟨opensComapSubtype W ballO, ⟨x.1, r, hball_W, rfl⟩,
      (mem_opensComapSubtype W ballO x).mpr (Metric.mem_ball_self hr), fun y hy ↦ ?_⟩
    exact (mem_opensMapSubtype.mp (hball ((mem_opensComapSubtype W ballO y).mp hy))).2
  · have hconv : ∀ r : Finset (Opens ↥W), r.Nonempty → (↑r : Set (Opens ↥W)) ⊆ B →
        Convex ℝ (opensMapSubtype W (r.inf id) : Set E) := by
      intro r hr hrb
      induction r using Finset.induction_on with
      | empty => exact absurd rfl hr.ne_empty
      | insert U s _ ih =>
        obtain ⟨p, rad, hUW, rfl⟩ := hrb (Finset.mem_insert_self U s)
        rcases s.eq_empty_or_nonempty with rfl | hs
        · rw [Finset.inf_insert, Finset.inf_empty, inf_top_eq, id_eq,
            opensMapSubtype_opensComapSubtype_eq hUW]
          exact convex_ball p rad
        · have hsub : (↑s : Set (Opens ↥W)) ⊆ B :=
            fun V hV ↦ hrb (Finset.mem_insert_of_mem hV)
          have hconv_s := ih hs hsub
          rw [Finset.inf_insert, id_eq, opensMapSubtype_inf_eq,
            opensMapSubtype_opensComapSubtype_eq hUW, Opens.coe_inf]
          exact (convex_ball p rad).inter hconv_s
    exact isDeRhamOpen_of_diffeomorph I I (opensMapSubtypeDiffeomorph W (t.inf id))
      (lemma_5_6_convex_open_de_rham n (opensMapSubtype W (t.inf id)) (hconv t ht htb))

/-- **Part 3 of de Rham's Theorem (General Model Space `H`)**: every open subset `W` of a
finite-dimensional model space `H` for `I : ModelWithCorners ℝ E H` is de Rham. -/
theorem thm_5_4_part3_open_model {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [T2Space H] [SigmaCompactSpace H] (W : Opens H) : IsDeRhamOpen I H W := by
  classical
  rw [isDeRhamOpen_iff]
  let _ := sigmaCompactSpace_opens I W
  let B : Set (Opens ↥W) := {U : Opens ↥W |
    ∃ (z : E) (r : ℝ),
      (⟨I ⁻¹' Metric.ball z r, Metric.isOpen_ball.preimage I.continuous⟩ : Opens H) ≤ W ∧
      U = opensComapSubtype W
        ⟨I ⁻¹' Metric.ball z r, Metric.isOpen_ball.preimage I.continuous⟩}
  refine thm_5_4_part2_deRham_basis I B ?_
  rw [isDeRhamBasis_iff_isBasis_and_finset_inf]
  refine ⟨?_, fun t ht htb ↦ ?_⟩
  · rw [Opens.isBasis_iff_nbhd]; intro O x hxO
    have hxI : I x.1 ∈ I.symm ⁻¹' (opensMapSubtype W O : Set H) := by
      simpa only [mem_preimage, I.left_inv] using
        SetLike.mem_coe.mpr (mem_opensMapSubtype.mpr ⟨x.2, hxO⟩)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      ((opensMapSubtype W O).isOpen.preimage I.continuous_symm) (I x.1) hxI
    let ballH : Opens H := ⟨I ⁻¹' Metric.ball (I x.1) r, Metric.isOpen_ball.preimage I.continuous⟩
    have hball_sub : ballH ≤ opensMapSubtype W O := fun y hy ↦ by
      change y ∈ (opensMapSubtype W O : Set H)
      simpa only [mem_preimage, I.left_inv] using hball hy
    have hball_W : ballH ≤ W := hball_sub.trans fun y hy ↦ (mem_opensMapSubtype.mp hy).1
    refine ⟨opensComapSubtype W ballH, ⟨I x.1, r, hball_W, rfl⟩,
      (mem_opensComapSubtype W ballH x).mpr (Metric.mem_ball_self hr), fun y hy ↦ ?_⟩
    exact (mem_opensMapSubtype.mp (hball_sub ((mem_opensComapSubtype W ballH y).mp hy))).2
  · have hrc : ∀ r : Finset (Opens ↥W), r.Nonempty → (↑r : Set (Opens ↥W)) ⊆ B →
        RelativelyConvex I (opensMapSubtype W (r.inf id) : Set H) := by
      intro r hr hrb
      induction r using Finset.induction_on with
      | empty => exact absurd rfl hr.ne_empty
      | insert U s _ ih =>
        obtain ⟨z, rad, hUW, rfl⟩ := hrb (Finset.mem_insert_self U s)
        have hrc_U : RelativelyConvex I
            ((⟨I ⁻¹' Metric.ball z rad, Metric.isOpen_ball.preimage I.continuous⟩ : Opens H) :
              Set H) :=
          RelativelyConvex.ball_preimage I z rad
        rcases s.eq_empty_or_nonempty with rfl | hs
        · rw [Finset.inf_insert, Finset.inf_empty, inf_top_eq, id_eq,
            opensMapSubtype_opensComapSubtype_eq hUW]
          exact hrc_U
        · have hsub : (↑s : Set (Opens ↥W)) ⊆ B :=
            fun V hV ↦ hrb (Finset.mem_insert_of_mem hV)
          have hrc_s := ih hs hsub
          rw [Finset.inf_insert, id_eq, opensMapSubtype_inf_eq,
            opensMapSubtype_opensComapSubtype_eq hUW, Opens.coe_inf]
          exact hrc_U.inter hrc_s
    exact isDeRhamOpen_of_diffeomorph I I (opensMapSubtypeDiffeomorph W (t.inf id))
      (isDeRhamOpen_of_convex I (opensMapSubtype W (t.inf id)) (hrc t ht htb).convex_image)

end Part3

/-! ### Part 4 and Theorem 5.4: De Rham's Theorem -/

section MainTheorem

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **Part 4 of de Rham's Theorem**: every Hausdorff, σ-compact, finite-dimensional `C^∞` manifold
`M` (with or without boundary/corners) admits a de Rham basis of chart neighborhoods diffeomorphic
to open subsets of the model space `H`, and is therefore de Rham by Part 2 and Part 3. -/
theorem thm_5_4_part4_manifold (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] : IsDeRhamManifold I M := by
  have : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  let B : Set (Opens M) := {U : Opens M | ∃ V : Opens H, Nonempty (U ≃ₘ⟮I, I⟯ V)}
  refine thm_5_4_part2_deRham_basis I B ?_
  rw [isDeRhamBasis_iff_isBasis_and_finset_inf]
  refine ⟨?_, fun s hs hsb ↦ ?_⟩
  · rw [Opens.isBasis_iff_nbhd]; intro W x hxW
    let U : Opens M := ⟨(chartAt H x).source ∩ (W : Set M),
      (chartAt H x).open_source.inter W.isOpen⟩
    let V : Opens H := ⟨(chartAt H x).target ∩ (chartAt H x).symm ⁻¹' (W : Set M),
      (chartAt H x).isOpen_inter_preimage_symm W.isOpen⟩
    exact ⟨U, ⟨V, ⟨chartInterDiffeomorph x W⟩⟩, ⟨mem_chart_source H x, hxW⟩, fun _ hy ↦ hy.2⟩
  · rcases hs with ⟨U₀, hU₀s⟩
    obtain ⟨V₀, ⟨Φ₀⟩⟩ := hsb hU₀s
    let _ := sigmaCompactSpace_opens I U₀
    let _ := sigmaCompactSpace_opens I V₀
    let _ := sigmaCompactSpace_opens I (s.inf id)
    let W₀ : Opens ↥V₀ := Φ₀.opensImage (opensComapSubtype U₀ (s.inf id))
    let Φ : ↥(s.inf id) ≃ₘ⟮I, I⟯ ↥(opensMapSubtype V₀ W₀) :=
      ((opensSubtypeEquiv (Finset.inf_le hU₀s)).trans
        (Φ₀.restrictToOpensImage (opensComapSubtype U₀ (s.inf id)))).trans
        (opensMapSubtypeDiffeomorph V₀ W₀)
    exact isDeRhamOpen_of_diffeomorph I I Φ (thm_5_4_part3_open_model I (opensMapSubtype V₀ W₀))

/-- **Theorem 5.4 (De Rham's Theorem, Bijectivity)**: for every Hausdorff, σ-compact,
finite-dimensional `C^∞` manifold `M` (with or without boundary/corners) and every degree `k : ℕ`,
the de Rham homomorphism `I : H^k_dR(M) →ₗ[ℝ] H^k(M; ℝ)` is bijective. -/
theorem thm_5_4_de_rham_theorem (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    Function.Bijective (deRhamHomomorphism I M k) :=
  (isDeRhamManifold_iff I M).mp (thm_5_4_part4_manifold I M) k

/-- **Theorem 5.4 (De Rham's Theorem, Linear Equivalence)**: `H^k_dR(M) ≃ₗ[ℝ] H^k(M; ℝ)`. -/
def thm_5_4_de_rham_equiv (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    deRhamCohomology I M k ≃ₗ[ℝ]
      (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  LinearEquiv.ofBijective (deRhamHomomorphism I M k) (thm_5_4_de_rham_theorem I M k)

@[simp]
theorem thm_5_4_de_rham_equiv_apply (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ)
    (c : deRhamCohomology I M k) :
    thm_5_4_de_rham_equiv I M k c = deRhamHomomorphism I M k c := by
  rw [thm_5_4_de_rham_equiv, LinearEquiv.ofBijective_apply]

/-- `thm_5_4_de_rham_equiv` agrees with `Manifold.DeRham.deRhamCohomologyEquivSingular`. -/
theorem thm_5_4_de_rham_equiv_eq_comparison (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] (k : ℕ) :
    thm_5_4_de_rham_equiv I M k = deRhamCohomologyEquivSingular I M k := by
  ext c
  rw [thm_5_4_de_rham_equiv_apply, deRhamCohomologyEquivSingular_apply, deRhamHomomorphism_apply]

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: de Rham's theorem instantiated on the circle `S¹`. -/
def circle_deRham_singular_iso (k : ℕ) :
    deRhamCohomology (𝓡 1) Circle k ≃ₗ[ℝ]
      (TopCat.of Circle).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  thm_5_4_de_rham_equiv (𝓡 1) Circle k

/-- Non-vacuity witness: de Rham's theorem instantiated on `ℝⁿ`. -/
def euclidean_deRham_singular_iso (n k : ℕ) :
    deRhamCohomology 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) k ≃ₗ[ℝ]
      (TopCat.of (EuclideanSpace ℝ (Fin n))).singularCohomology (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ) k :=
  thm_5_4_de_rham_equiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) k

end Witnesses

end Papers.arxiv_2411_06296
