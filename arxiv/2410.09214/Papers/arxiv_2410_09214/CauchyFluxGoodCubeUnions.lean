module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxGoodCubes

/-!
# Recovery of the Cauchy Flux on Finite Unions of Good Cubes

This module formalizes Section 9.1, Lemma 9.4 (`\label{lem:good_cube_union}`,
`\label{eq:closure_union}`, `\label{eq:two_sided_recovery}`, `\label{eq:V_flux_add}`,
lines 3943–4106) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended
Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`),
under standard Lean axioms.

## Main declarations & source correspondence

- **Collection $\mathcal{V}_\Omega$ (`\label{eq:closure_union}`, lines 3946–3951)**:
  `goodCubeUnionCollection`, `mem_goodCubeUnionCollection`.
- **Lemma 9.4 (`\label{lem:good_cube_union}`, `\label{eq:two_sided_recovery}`,
  `\label{eq:V_flux_add}`, lines 3952–4106)**: `exists_elementary_goodCube_refinement`,
  `goodCubeUnion_strongAdapted_and_frontier_null`, `goodCubeUnion_flux_eq_sum_disjoint`,
  `goodCubeUnion_recovery`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))

/-! ### Lemma 9.4: Recovery on finite unions of good cubes -/

section GoodCubeUnion
variable {n : ℕ}

/-- Collection $\mathcal{V}_\Omega$ of interiors of finite unions of closures of cubes from
$\mathcal{Q}_\Omega$ (`\label{eq:closure_union}`, Lemma 9.4, `main.tex` lines 3946–3951). -/
def goodCubeUnionCollection (𝒬 : Set (Set (Euc (Fin n)))) : Set (Set (Euc (Fin n))) :=
  {V | ∃ (k : ℕ) (Q : Fin k → Set (Euc (Fin n))),
    (∀ r : Fin k, Q r ∈ 𝒬) ∧ V = interior (⋃ r : Fin k, closure (Q r))}

theorem mem_goodCubeUnionCollection {𝒬 : Set (Set (Euc (Fin n)))} {V : Set (Euc (Fin n))} :
    V ∈ goodCubeUnionCollection 𝒬 ↔ ∃ (k : ℕ) (Q : Fin k → Set (Euc (Fin n))),
      (∀ r : Fin k, Q r ∈ 𝒬) ∧ V = interior (⋃ r : Fin k, closure (Q r)) := Iff.rfl

private lemma eq_of_nonempty_Ioo_inter_grid {G : Set ℝ} {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : u₁ ∈ G) (hv₁ : v₁ ∈ G) (hmin₁ : ∀ g ∈ G, ¬ (u₁ < g ∧ g < v₁))
    (hu₂ : u₂ ∈ G) (hv₂ : v₂ ∈ G) (hmin₂ : ∀ g ∈ G, ¬ (u₂ < g ∧ g < v₂))
    (hne : (Ioo u₁ v₁ ∩ Ioo u₂ v₂).Nonempty) : u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨t, ⟨ht₁, ht₁'⟩, ⟨ht₂, ht₂'⟩⟩ := hne
  have hu : u₁ = u₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact False.elim (hmin₁ u₂ hu₂ ⟨hlt, ht₂.trans ht₁'⟩)
    · rfl
    · exact False.elim (hmin₂ u₁ hu₁ ⟨hgt, ht₁.trans ht₂'⟩)
  subst hu; refine ⟨rfl, ?_⟩
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact False.elim (hmin₂ v₁ hv₁ ⟨ht₁.trans ht₁', hlt⟩)
  · rfl
  · exact False.elim (hmin₁ v₂ hv₂ ⟨ht₂.trans ht₂', hgt⟩)

private lemma exists_elementary_grid_Icc_local (G : Finset ℝ) {α β t : ℝ}
    (hα : α ∈ G) (hβ : β ∈ G) (hαβ : α < β) (ht : t ∈ Icc α β) :
    ∃ u ∈ G, ∃ v ∈ G, u < v ∧ (∀ g ∈ G, ¬ (u < g ∧ g < v)) ∧ Ioo u v ⊆ Ioo α β ∧ t ∈ Icc u v := by
  classical
  let S := G.filter (fun g ↦ α ≤ g ∧ g ≤ β)
  have hαS : α ∈ S := Finset.mem_filter.mpr ⟨hα, le_rfl, hαβ.le⟩
  have hβS : β ∈ S := Finset.mem_filter.mpr ⟨hβ, hαβ.le, le_rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htβ
  · let L := S.filter (fun g ↦ g < t)
    have hL_ne : L.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαS, hαβ⟩⟩
    obtain ⟨huS, hut⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL_ne)
    obtain ⟨huG, hαu, -⟩ := Finset.mem_filter.mp huS
    refine ⟨L.max' hL_ne, huG, t, hβ, hut, fun g hg ⟨hug, hgt⟩ ↦ ?_,
      fun s hs ↦ ⟨hαu.trans_lt hs.1, hs.2⟩, ⟨hut.le, le_rfl⟩⟩
    exact not_lt_of_ge (Finset.le_max' L g (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hg, (hαu.trans_lt hug).le, hgt.le⟩, hgt⟩)) hug
  · let L := S.filter (fun g ↦ g ≤ t); let R := S.filter (fun g ↦ t < g)
    have hL_ne : L.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαS, ht.1⟩⟩
    have hR_ne : R.Nonempty := ⟨β, Finset.mem_filter.mpr ⟨hβS, htβ⟩⟩
    obtain ⟨huS, hut⟩ := Finset.mem_filter.mp (Finset.max'_mem L hL_ne)
    obtain ⟨hvS, htv⟩ := Finset.mem_filter.mp (Finset.min'_mem R hR_ne)
    obtain ⟨huG, hαu, -⟩ := Finset.mem_filter.mp huS
    obtain ⟨hvG, -, hvβ⟩ := Finset.mem_filter.mp hvS
    refine ⟨L.max' hL_ne, huG, R.min' hR_ne, hvG, hut.trans_lt htv, fun g hg ⟨hug, hgv⟩ ↦ ?_,
      fun s hs ↦ ⟨hαu.trans_lt hs.1, hs.2.trans_le hvβ⟩, ⟨hut, htv.le⟩⟩
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨hg, (hαu.trans_lt hug).le, (hgv.trans_le hvβ).le⟩
    rcases le_or_gt g t with hgt | htg
    · exact not_lt_of_ge (Finset.le_max' L g (Finset.mem_filter.mpr ⟨hgS, hgt⟩)) hug
    · exact not_lt_of_ge (Finset.min'_le R g (Finset.mem_filter.mpr ⟨hgS, htg⟩)) hgv

private lemma cubeOpenFace_eq_setOf {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (j : Fin n) (side : Bool) :
    cubeOpenFace a b (j, side) = {y : Euc (Fin n) | y.ofLp j = (if side then b j else a j) ∧
      ∀ i : Fin n, i ≠ j → a i < y.ofLp i ∧ y.ofLp i < b i} := by
  ext y
  rw [cubeOpenFace_def, mem_inter_iff, Set.mem_sdiff, frontier_openCube hab, Set.mem_sdiff,
    mem_closedCube, mem_openCube, mem_cubeTwoSkeleton, mem_coordHyperplane, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨hy_cl, _⟩, hy_nsk⟩, hyj⟩; refine ⟨hyj, fun i hij ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hy_cl i; have hy_cl_mem : y ∈ closedCube a b := mem_closedCube.mpr hy_cl
    refine ⟨lt_of_le_of_ne h1 fun heq ↦ hy_nsk ⟨hy_cl_mem, i, j, hij, Or.inl heq.symm, ?_⟩,
      lt_of_le_of_ne h2 fun heq ↦ hy_nsk ⟨hy_cl_mem, i, j, hij, Or.inr heq, ?_⟩⟩ <;>
    · cases side <;> [exact Or.inl hyj; exact Or.inr hyj]
  · rintro ⟨hyj, hy_oo⟩
    have hy_cl : ∀ i : Fin n, y.ofLp i ∈ Icc (a i) (b i) := fun i ↦
      if hij : i = j then by subst hij; rw [hyj]; cases side <;> simp [(hab i).le]
      else Ioo_subset_Icc_self (hy_oo i hij)
    refine ⟨⟨⟨hy_cl, fun hall ↦ ?_⟩, fun ⟨_, i₁, i₂, hne, hi₁, hi₂⟩ ↦ ?_⟩, hyj⟩
    · have hj_oo := hall j; rw [hyj] at hj_oo
      cases side <;> [exact hj_oo.1.ne rfl; exact hj_oo.2.ne rfl]
    · have h_eq_j (i : Fin n) (hi : y.ofLp i = a i ∨ y.ofLp i = b i) : i = j := by
        by_contra hij; rcases hi with h1 | h2 <;> linarith [(hy_oo i hij).1, (hy_oo i hij).2]
      exact hne ((h_eq_j i₁ hi₁).trans (h_eq_j i₂ hi₂).symm)

/-- **Lemma 9.4 Step 1 (elementary good-cube grid refinement)**: any finite family of cubes in
`goodCubeCollection Ω x₀` refines into pairwise disjoint elementary grid subcubes belonging to
`goodCubeCollection Ω x₀` with the same union of closures. -/
theorem exists_elementary_goodCube_refinement {Ω : Set (Euc (Fin n))} (x₀ : Euc (Fin n)) {k : ℕ}
    {Q : Fin k → Set (Euc (Fin n))} (hQ : ∀ r : Fin k, Q r ∈ goodCubeCollection Ω x₀) :
    ∃ (G : Fin n → Finset ℝ) (refined : Finset ((Fin n → ℚ) × (Fin n → ℚ))),
      (∀ i : Fin n, ∀ g ∈ G i, ∃ q : ℚ, g = x₀.ofLp i + (q : ℝ)) ∧
      (∀ p ∈ refined,
        let ap := fun i : Fin n ↦ x₀.ofLp i + (p.1 i : ℝ)
        let bp := fun i : Fin n ↦ x₀.ofLp i + (p.2 i : ℝ)
        (∀ i : Fin n, p.1 i < p.2 i) ∧
        (∀ i : Fin n, ap i ∈ G i ∧ bp i ∈ G i ∧ ∀ g ∈ G i, ¬ (ap i < g ∧ g < bp i)) ∧
        IsCompactlyContained (openCube ap bp) Ω ∧
        openCube ap bp ∈ goodCubeCollection Ω x₀ ∧
        ∃ r : Fin k, openCube ap bp ⊆ Q r) ∧
      (refined : Set ((Fin n → ℚ) × (Fin n → ℚ))).PairwiseDisjoint
        (fun p ↦ openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ))
          (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))) ∧
      (⋃ p ∈ refined, closure (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ))
        (fun i ↦ x₀.ofLp i + (p.2 i : ℝ)))) = ⋃ r : Fin k, closure (Q r) := by
  classical
  choose q₁ q₂ hq_lt hQΩ hQ_eq using fun r ↦ mem_goodCubeCollection.mp (hQ r)
  let a : Fin k → Fin n → ℝ := fun r i ↦ x₀.ofLp i + (q₁ r i : ℝ)
  let b : Fin k → Fin n → ℝ := fun r i ↦ x₀.ofLp i + (q₂ r i : ℝ)
  have hab (r : Fin k) (i : Fin n) : a r i < b r i := by
    dsimp [a, b]; linarith [show (q₁ r i : ℝ) < (q₂ r i : ℝ) by exact_mod_cast hq_lt r i]
  let G_rat : Fin n → Finset ℚ := fun i ↦
    Finset.univ.image (fun r : Fin k ↦ q₁ r i) ∪ Finset.univ.image (fun r : Fin k ↦ q₂ r i)
  let shiftEmb (i : Fin n) : ℚ ↪ ℝ :=
    { toFun := fun q ↦ x₀.ofLp i + (q : ℝ)
      inj' := fun u v h ↦ by exact_mod_cast add_left_cancel h }
  let G : Fin n → Finset ℝ := fun i ↦ (G_rat i).map (shiftEmb i)
  have hmemG (i : Fin n) (g : ℝ) : g ∈ G i ↔ ∃ q ∈ G_rat i, g = x₀.ofLp i + (q : ℝ) := by
    simp only [G, Finset.mem_map, shiftEmb]
    exact ⟨fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, heq.symm⟩, fun ⟨q, hq, heq⟩ ↦ ⟨q, hq, heq.symm⟩⟩
  let elemI : Fin n → Finset (ℚ × ℚ) := fun i ↦
    (G_rat i ×ˢ G_rat i).filter (fun uv ↦ uv.1 < uv.2 ∧
      ∀ q ∈ G_rat i, ¬ (uv.1 < q ∧ q < uv.2))
  let splitPair : (Fin n → ℚ × ℚ) ↪ (Fin n → ℚ) × (Fin n → ℚ) :=
    { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      inj' := fun _ _ h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h; ext i <;> [exact congrFun h1 i; exact congrFun h2 i] }
  let refined : Finset ((Fin n → ℚ) × (Fin n → ℚ)) :=
    ((Fintype.piFinset elemI).map splitPair).filter fun p ↦
      ∃ r : Fin k, openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ))
        (fun i ↦ x₀.ofLp i + (p.2 i : ℝ)) ⊆ openCube (a r) (b r)
  have href_elem {p : (Fin n → ℚ) × (Fin n → ℚ)} (hp : p ∈ refined) (i : Fin n) :
      p.1 i ∈ G_rat i ∧ p.2 i ∈ G_rat i ∧ p.1 i < p.2 i ∧
        ∀ q ∈ G_rat i, ¬ (p.1 i < q ∧ q < p.2 i) := by
    obtain ⟨hp_cand, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hp_cand
    obtain ⟨hprod, hlt, hmin⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)
    exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, hlt, hmin⟩
  have hno_between {p : (Fin n → ℚ) × (Fin n → ℚ)} (hp : p ∈ refined) (i : Fin n) :
      ∀ g ∈ G i, ¬ (x₀.ofLp i + (p.1 i : ℝ) < g ∧ g < x₀.ofLp i + (p.2 i : ℝ)) := by
    intro g hg ⟨h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := (hmemG i g).mp hg
    have hq1 : p.1 i < q := by exact_mod_cast (by linarith : (p.1 i : ℝ) < (q : ℝ))
    have hq2 : q < p.2 i := by exact_mod_cast (by linarith : (q : ℝ) < (p.2 i : ℝ))
    exact (href_elem hp i).2.2.2 q hq ⟨hq1, hq2⟩
  refine ⟨G, refined, fun i g hg ↦ by obtain ⟨q, _, hq⟩ := (hmemG i g).mp hg; exact ⟨q, hq⟩,
    fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, ?_⟩
  · obtain ⟨_, r, hsub⟩ := Finset.mem_filter.mp hp
    have hcc : IsCompactlyContained
        (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))) Ω :=
      (hQΩ r).mono_left hsub
    refine ⟨fun i ↦ (href_elem hp i).2.2.1,
      fun i ↦ ⟨(hmemG i _).mpr ⟨p.1 i, (href_elem hp i).1, rfl⟩,
        (hmemG i _).mpr ⟨p.2 i, (href_elem hp i).2.1, rfl⟩, hno_between hp i⟩,
      hcc, mem_goodCubeCollection.mpr ⟨p.1, p.2, fun i ↦ (href_elem hp i).2.2.1, hcc, rfl⟩, r,
      hQ_eq r ▸ hsub⟩
  · rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne_inter
    obtain ⟨z, hz₁, hz₂⟩ := Set.nonempty_iff_ne_empty.mpr hne_inter
    rw [mem_openCube] at hz₁ hz₂
    have heq_coord (i : Fin n) : p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := by
      have hreal := eq_of_nonempty_Ioo_inter_grid (G := (G i : Set ℝ))
        ((hmemG i _).mpr ⟨p₁.1 i, (href_elem hp₁ i).1, rfl⟩)
        ((hmemG i _).mpr ⟨p₁.2 i, (href_elem hp₁ i).2.1, rfl⟩) (hno_between hp₁ i)
        ((hmemG i _).mpr ⟨p₂.1 i, (href_elem hp₂ i).1, rfl⟩)
        ((hmemG i _).mpr ⟨p₂.2 i, (href_elem hp₂ i).2.1, rfl⟩) (hno_between hp₂ i)
        ⟨z.ofLp i, hz₁ i, hz₂ i⟩
      exact ⟨by exact_mod_cast add_left_cancel hreal.1,
        by exact_mod_cast add_left_cancel hreal.2⟩
    exact hne (Prod.ext (funext fun i ↦ (heq_coord i).1) (funext fun i ↦ (heq_coord i).2))
  · refine Subset.antisymm (iUnion₂_subset fun p hp ↦ ?_) (iUnion_subset fun r x hx ↦ ?_)
    · obtain ⟨_, r, hsub⟩ := Finset.mem_filter.mp hp
      exact (closure_mono (hQ_eq r ▸ hsub)).trans (subset_iUnion (fun r ↦ closure (Q r)) r)
    · rw [hQ_eq r, closure_openCube (hab r), mem_closedCube] at hx
      have hcell (i : Fin n) : ∃ uv : ℚ × ℚ, uv ∈ elemI i ∧
          Ioo (x₀.ofLp i + (uv.1 : ℝ)) (x₀.ofLp i + (uv.2 : ℝ)) ⊆ Ioo (a r i) (b r i) ∧
          x.ofLp i ∈ Icc (x₀.ofLp i + (uv.1 : ℝ)) (x₀.ofLp i + (uv.2 : ℝ)) := by
        have haG : a r i ∈ G i := (hmemG i _).mpr
          ⟨q₁ r i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)), rfl⟩
        have hbG : b r i ∈ G i := (hmemG i _).mpr
          ⟨q₂ r i, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)), rfl⟩
        obtain ⟨u, huG, v, hvG, huv, hmin, hsub, hx_uv⟩ :=
          exists_elementary_grid_Icc_local (G i) haG hbG (hab r i) (hx i)
        obtain ⟨qu, hquG, rfl⟩ := (hmemG i u).mp huG
        obtain ⟨qv, hqvG, rfl⟩ := (hmemG i v).mp hvG
        have hquv : qu < qv := by exact_mod_cast (by linarith : (qu : ℝ) < (qv : ℝ))
        refine ⟨(qu, qv), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hquG, hqvG⟩, hquv,
          fun q hq ⟨h1, h2⟩ ↦ hmin (x₀.ofLp i + (q : ℝ)) ((hmemG i _).mpr ⟨q, hq, rfl⟩)
            ⟨by linarith [show (qu : ℝ) < q by exact_mod_cast h1],
              by linarith [show (q : ℝ) < qv by exact_mod_cast h2]⟩⟩, hsub, hx_uv⟩
      choose f hf using hcell
      have hp_ref : splitPair f ∈ refined := Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨f, Fintype.mem_piFinset.mpr fun i ↦ (hf i).1, rfl⟩,
          r, fun z hz ↦ mem_openCube.mpr fun i ↦ (hf i).2.1 (mem_openCube.mp hz i)⟩
      refine mem_biUnion hp_ref ?_
      have hab_f : ∀ i : Fin n,
          x₀.ofLp i + ((splitPair f).1 i : ℝ) < x₀.ofLp i + ((splitPair f).2 i : ℝ) := fun i ↦ by
        linarith [show ((splitPair f).1 i : ℝ) < (splitPair f).2 i by
          exact_mod_cast (href_elem hp_ref i).2.2.1]
      rw [closure_openCube hab_f, mem_closedCube]
      exact fun i ↦ (hf i).2.2

private lemma closure_interior_biUnion_closure_openCube {ι : Type*} (s : Finset ι)
    {a b : ι → Fin n → ℝ} :
    closure (interior (⋃ p ∈ s, closure (openCube (a p) (b p)))) =
      ⋃ p ∈ s, closure (openCube (a p) (b p)) := by
  have hcl_closed : IsClosed (⋃ p ∈ s, closure (openCube (a p) (b p))) :=
    isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
  refine Subset.antisymm (closure_minimal interior_subset hcl_closed)
    (iUnion₂_subset fun p hp ↦ ?_)
  exact closure_mono (interior_maximal (subset_closure.trans
    (subset_biUnion_of_mem (u := fun q ↦ closure (openCube (a q) (b q))) hp))
    (isOpen_openCube _ _))

private lemma parallelSet_mono_open {W V : Set (Euc (Fin n))} (hW : IsOpen W) (hV : IsOpen V)
    (hWV : W ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    parallelSet W ε ⊆ parallelSet V ε := by
  intro x hx
  rw [parallelSet_of_pos W hε] at hx
  rw [parallelSet_of_pos V hε]
  refine ⟨hWV hx.1, hx.2.trans_le ?_⟩
  rw [infEDist_frontier_eq_infEDist_compl hW hx.1,
    infEDist_frontier_eq_infEDist_compl hV (hWV hx.1)]
  exact Metric.infEDist_anti (compl_subset_compl.mpr hWV)

/-- **Lemma 9.4 Step 2**: for every $V \in \mathcal{V}_\Omega$, $V$ is open and compactly contained
in $\Omega$, $\mu(\partial V) = 0$, $V \in \widetilde{\mathcal{O}}_\mu$, and
$(\overline{V})^{\mathrm{c}} \in \widetilde{\mathcal{O}}_\mu$. -/
theorem goodCubeUnion_strongAdapted_and_frontier_null {Ω V : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {x₀ : Euc (Fin n)} (hx₀ : IsGoodCubeShift Ω σ μ ℱ x₀)
    (hV : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) :
    IsOpen V ∧ IsCompactlyContained V Ω ∧ μ (frontier V) = 0 ∧
      V ∈ strongAdaptedOpenClass Ω μ ∧
      (closure V)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ := by
  let _ := hℱ.isFiniteMeasure_mu
  obtain ⟨k, Q, hQ, hV_eq⟩ := hV
  obtain ⟨_, refined, -, href, -, hcov⟩ := exists_elementary_goodCube_refinement x₀ hQ
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  have hV_ref : V = interior (⋃ p ∈ refined, closure (openCube (a p) (b p))) := by
    rw [hV_eq, ← hcov]
  have hclV : closure V = ⋃ p ∈ refined, closure (openCube (a p) (b p)) := by
    rw [hV_ref, closure_interior_biUnion_closure_openCube refined]
  have hV_open : IsOpen V := hV_eq ▸ isOpen_interior
  have hVΩ : IsCompactlyContained V Ω := isCompactlyContained_iff.mpr
    ⟨hclV ▸ refined.isCompact_biUnion fun p hp ↦ (href p hp).2.2.1.isCompact_closure,
      hclV ▸ iUnion₂_subset fun p hp ↦ (href p hp).2.2.1.closure_subset⟩
  let W := ⋃ p ∈ refined, openCube (a p) (b p)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_openCube _ _
  have hWV : W ⊆ V := hV_ref ▸ interior_maximal (iUnion₂_mono fun _ _ ↦ subset_closure) hW_open
  have hfr_each (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :
      μ (frontier (openCube (a p) (b p))) = 0 :=
    (isGoodCubeShift_cube_props hℱ hx₀ (href p hp).1 (href p hp).2.2.1).2.2.1
  have hcl_sdiff_W : closure V \ W ⊆ ⋃ p ∈ refined, frontier (openCube (a p) (b p)) := by
    intro x ⟨hxcl, hxnW⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hclV ▸ hxcl)
    refine mem_biUnion hp ?_
    rw [(isOpen_openCube (a p) (b p)).frontier_eq]
    exact ⟨hxp, fun hx_op ↦ hxnW (mem_biUnion hp hx_op)⟩
  have hfrV_null : μ (frontier V) = 0 := by
    have hsub : frontier V ⊆ ⋃ p ∈ refined, frontier (openCube (a p) (b p)) := by
      rw [hV_open.frontier_eq]
      exact (sdiff_subset_sdiff subset_rfl hWV).trans hcl_sdiff_W
    exact measure_mono_null hsub ((measure_biUnion_null_iff refined.countable_toSet).mpr hfr_each)
  have hVW_null : μ (V \ W) = 0 :=
    measure_mono_null ((sdiff_subset_sdiff subset_closure subset_rfl).trans hcl_sdiff_W)
      ((measure_biUnion_null_iff refined.countable_toSet).mpr hfr_each)
  have hW_str : W ∈ strongAdaptedOpenClass Ω μ := by
    classical
    suffices ∀ s : Finset ((Fin n → ℚ) × (Fin n → ℚ)), s ⊆ refined →
        (⋃ p ∈ s, openCube (a p) (b p)) ∈ strongAdaptedOpenClass Ω μ from this refined subset_rfl
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have hemp : (⋃ p ∈ (∅ : Finset _), openCube (a p) (b p)) = ∅ := by simp
      rw [hemp]
      refine mem_strongAdaptedOpenClass.mpr ⟨isOpen_empty, isCompactlyContained_empty Ω, ?_⟩
      rw [collarLimSup_eq_limsup_sdiff_parallelSet]; simp
    | insert p s hps ih =>
      have hp_ref : p ∈ refined := hs (Finset.mem_insert_self p s)
      have hp_str := (isGoodCubeShift_cube_props hℱ hx₀ (href p hp_ref).1
        (href p hp_ref).2.2.1).1
      rw [Finset.set_biUnion_insert]
      exact union_mem_strongAdaptedOpenClass hp_str
        (ih (Finset.subset_insert p s |>.trans hs))
  have hV_str : V ∈ strongAdaptedOpenClass Ω μ := by
    refine mem_strongAdaptedOpenClass.mpr ⟨hV_open, hVΩ, ?_⟩
    rw [collarLimSup_eq_limsup_sdiff_parallelSet]
    have hW_lt := (mem_strongAdaptedOpenClass.mp hW_str).2.2
    rw [collarLimSup_eq_limsup_sdiff_parallelSet] at hW_lt
    refine (Filter.limsup_le_limsup ?_).trans_lt hW_lt
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_le_mul_right ?_ _
    have hsub : V \ parallelSet V ε ⊆ (V \ W) ∪ (W \ parallelSet W ε) := by
      intro x ⟨hxV, hxnp⟩; by_cases hxW : x ∈ W
      · exact Or.inr ⟨hxW, fun hxpW ↦ hxnp (parallelSet_mono_open hW_open hV_open hWV hε hxpW)⟩
      · exact Or.inl ⟨hxV, hxW⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hVW_null, zero_add]))
  have hVc_str : (closure V)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ := by
    rw [hclV, Set.compl_iUnion₂]
    classical
    suffices ∀ s : Finset ((Fin n → ℚ) × (Fin n → ℚ)), s ⊆ refined →
        (⋂ p ∈ s, (closure (openCube (a p) (b p)))ᶜ) ∈ globalStrongAdaptedOpenClass Ω μ from
      this refined subset_rfl
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have huniv : (⋂ p ∈ (∅ : Finset _), (closure (openCube (a p) (b p)))ᶜ) = univ := by simp
      rw [huniv]
      refine mem_globalStrongAdaptedOpenClass.mpr ⟨isOpen_univ, ?_⟩
      rw [collarLimSup_eq_limsup_sdiff_parallelSet]; simp [parallelSet_univ]
    | insert p s hps ih =>
      have hp_ref : p ∈ refined := hs (Finset.mem_insert_self p s)
      have hp_str := (isGoodCubeShift_cube_props hℱ hx₀ (href p hp_ref).1
        (href p hp_ref).2.2.1).2.1
      rw [Finset.set_biInter_insert]
      exact inter_mem_globalStrongAdaptedOpenClass hp_str
        (ih (Finset.subset_insert p s |>.trans hs))
  exact ⟨hV_open, hVΩ, hfrV_null, hV_str, hVc_str⟩

private lemma openFace_disjoint_grid_twoSkeleton {G : Fin n → Finset ℝ}
    {a₁ b₁ a₂ b₂ : Fin n → ℝ} (hab₁ : ∀ i : Fin n, a₁ i < b₁ i)
    (hmin₁ : ∀ i : Fin n, ∀ g ∈ G i, ¬ (a₁ i < g ∧ g < b₁ i))
    (ha₂ : ∀ i : Fin n, a₂ i ∈ G i) (hb₂ : ∀ i : Fin n, b₂ i ∈ G i) (p : Fin n × Bool) :
    Disjoint (cubeOpenFace a₁ b₁ p) (cubeTwoSkeleton a₂ b₂) := by
  rw [disjoint_left]
  intro x hxF hxSk
  rw [cubeOpenFace_eq_setOf hab₁ p.1 p.2] at hxF
  rw [mem_cubeTwoSkeleton] at hxSk
  obtain ⟨_, i₁, i₂, hne, hi₁, hi₂⟩ := hxSk
  by_cases h1 : i₁ = p.1
  · have h2 : i₂ ≠ p.1 := fun h ↦ hne (h1.trans h.symm)
    have hIoo := hxF.2 i₂ h2
    rcases hi₂ with heq | heq <;>
      [exact hmin₁ i₂ (a₂ i₂) (ha₂ i₂) (heq ▸ hIoo);
       exact hmin₁ i₂ (b₂ i₂) (hb₂ i₂) (heq ▸ hIoo)]
  · have hIoo := hxF.2 i₁ h1
    rcases hi₁ with heq | heq <;>
      [exact hmin₁ i₁ (a₂ i₁) (ha₂ i₁) (heq ▸ hIoo);
       exact hmin₁ i₁ (b₂ i₁) (hb₂ i₁) (heq ▸ hIoo)]

private lemma grid_cubeOpenFace_eq_or_disjoint {G : Fin n → Finset ℝ}
    {a₁ b₁ a₂ b₂ : Fin n → ℝ} (hab₁ : ∀ i : Fin n, a₁ i < b₁ i)
    (hab₂ : ∀ i : Fin n, a₂ i < b₂ i)
    (hg₁ : ∀ i : Fin n, a₁ i ∈ G i ∧ b₁ i ∈ G i ∧ ∀ g ∈ G i, ¬ (a₁ i < g ∧ g < b₁ i))
    (hg₂ : ∀ i : Fin n, a₂ i ∈ G i ∧ b₂ i ∈ G i ∧ ∀ g ∈ G i, ¬ (a₂ i < g ∧ g < b₂ i))
    (s₁ s₂ : Fin n × Bool) :
    cubeOpenFace a₁ b₁ s₁ = cubeOpenFace a₂ b₂ s₂ ∨
      Disjoint (cubeOpenFace a₁ b₁ s₁) (cubeOpenFace a₂ b₂ s₂) := by
  by_cases hdisj : Disjoint (cubeOpenFace a₁ b₁ s₁) (cubeOpenFace a₂ b₂ s₂)
  · exact Or.inr hdisj
  · left
    rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hx₁, hx₂⟩ := hdisj
    rw [cubeOpenFace_eq_setOf hab₁ s₁.1 s₁.2] at hx₁
    rw [cubeOpenFace_eq_setOf hab₂ s₂.1 s₂.2] at hx₂
    have hj_eq : s₁.1 = s₂.1 := by
      by_contra hne
      have hx₁_s₂ := hx₁.2 s₂.1 (Ne.symm hne)
      have hc₂_G : (if s₂.2 then b₂ s₂.1 else a₂ s₂.1) ∈ G s₂.1 := by
        cases s₂.2 <;> [exact (hg₂ s₂.1).1; exact (hg₂ s₂.1).2.1]
      exact (hg₁ s₂.1).2.2 _ hc₂_G (hx₂.1 ▸ hx₁_s₂)
    have hother_eq (i : Fin n) (hi : i ≠ s₁.1) : a₁ i = a₂ i ∧ b₁ i = b₂ i :=
      eq_of_nonempty_Ioo_inter_grid (G := (G i : Set ℝ))
        (hg₁ i).1 (hg₁ i).2.1 (hg₁ i).2.2 (hg₂ i).1 (hg₂ i).2.1 (hg₂ i).2.2
        ⟨x.ofLp i, hx₁.2 i hi, hx₂.2 i (hj_eq ▸ hi)⟩
    have hc_eq : (if s₂.2 then b₂ s₁.1 else a₂ s₁.1) = (if s₁.2 then b₁ s₁.1 else a₁ s₁.1) := by
      have h2 := hx₂.1; rw [← hj_eq] at h2; exact h2.symm.trans hx₁.1
    rw [cubeOpenFace_eq_setOf hab₁ s₁.1 s₁.2, cubeOpenFace_eq_setOf hab₂ s₂.1 s₂.2]
    ext y
    simp only [Set.mem_ofPred_eq, ← hj_eq, hc_eq]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
    rw [(hother_eq i hi).1, (hother_eq i hi).2]

private lemma collarWeakStarLimit_goodCubeUnion_le_sum {ι : Type*}
    {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) {μ νV : Measure (Euc (Fin n))} [IsFiniteMeasure μ]
    (s : Finset ι) {a b : ι → Fin n → ℝ} (hab : ∀ p ∈ s, ∀ i : Fin n, a p i < b p i)
    (hQΩ : ∀ p ∈ s, IsCompactlyContained (openCube (a p) (b p)) Ω)
    (hgood : ∀ p ∈ s, ∀ i : Fin n,
      a p i ∉ badHyperplaneSetMu Ω μ i ∧ b p i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : ∀ p ∈ s, HasNullCubeTwoSkeleton Ω μ (a p) (b p))
    (hνV : IsCollarWeakStarLimit Ω μ (interior (⋃ p ∈ s, closure (openCube (a p) (b p)))) νV) :
    νV ≤ ∑ p ∈ s, cubeCollarLimit Ω μ (a p) (b p) := by
  classical
  let V := interior (⋃ p ∈ s, closure (openCube (a p) (b p)))
  let W := ⋃ p ∈ s, openCube (a p) (b p)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_openCube _ _
  have hV_open : IsOpen V := isOpen_interior
  have hWV : W ⊆ V := interior_maximal (iUnion₂_mono fun _ _ ↦ subset_closure) hW_open
  have hVW_null : μ (V \ W) = 0 := by
    have hsub : V \ W ⊆ ⋃ p ∈ s, frontier (openCube (a p) (b p)) := fun x ⟨hxV, hxnW⟩ ↦ by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (interior_subset hxV)
      exact mem_biUnion hp ((isOpen_openCube (a p) (b p)).frontier_eq.symm ▸
        ⟨hxp, fun hx_op ↦ hxnW (mem_biUnion hp hx_op)⟩)
    exact measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr fun p hp ↦
      mu_frontier_openCube_eq_zero (hab p hp) (hQΩ p hp) (hgood p hp))
  obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνV
  let _ := hweak.isFiniteMeasure
  let ν : ι → Measure (Euc (Fin n)) := fun p ↦ cubeCollarLimit Ω μ (a p) (b p)
  have hν_nhds (p : ι) (hp : p ∈ s) :
      TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (openCube (a p) (b p))) (ν p) :=
    tendstoWeakStarOn_openCube hΩ (hab p hp) (hQΩ p hp) (hgood p hp) (hskel p hp)
  have hfin_p (p : ι) (hp : p ∈ s) : IsFiniteMeasure (ν p) := (hν_nhds p hp).isFiniteMeasure
  have hfin_sub : ∀ u : Finset ι, (∀ q ∈ u, IsFiniteMeasure (ν q)) →
      IsFiniteMeasure (∑ q ∈ u, ν q) := fun u hu ↦ by
    induction u using Finset.induction_on with
    | empty => exact ⟨by simp⟩
    | insert q u hqu ihu =>
      refine ⟨?_⟩
      rw [Finset.sum_insert hqu, add_apply]
      exact ENNReal.add_lt_top.mpr
        ⟨@measure_lt_top _ _ (ν q) (hu q (Finset.mem_insert_self q u)) univ,
          @measure_lt_top _ _ (∑ r ∈ u, ν r)
            (ihu fun r hr ↦ hu r (Finset.mem_insert_of_mem hr)) univ⟩
  let _ : IsFiniteMeasure (∑ p ∈ s, ν p) := hfin_sub s hfin_p
  refine (measure_le_restrict_of_forall_nonneg_integral_le hΩ hweak.isMeasureConcentratedOn
    fun φ hφ hc hsφ hφ_nn ↦ ?_).trans Measure.restrict_le_self
  have hφ_int : Integrable φ μ := hφ.integrable_of_hasCompactSupport hc
  have hint_sum : ∀ u : Finset ι, (∀ q ∈ u, IsFiniteMeasure (ν q)) →
      ∫ x, φ x ∂(∑ p ∈ u, ν p) = ∑ p ∈ u, ∫ x, φ x ∂(ν p) := fun u hu ↦ by
    induction u using Finset.induction_on with
    | empty => simp
    | insert p t hpt ih =>
      let _ : IsFiniteMeasure (ν p) := hu p (Finset.mem_insert_self p t)
      let _ : IsFiniteMeasure (∑ q ∈ t, ν q) :=
        hfin_sub t fun q hq ↦ hu q (Finset.mem_insert_of_mem hq)
      rw [Finset.sum_insert hpt, Finset.sum_insert hpt,
        integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
          (hφ.integrable_of_hasCompactSupport hc),
        ih fun q hq ↦ hu q (Finset.mem_insert_of_mem hq)]
  rw [hint_sum s hfin_p]
  have hscale_le : ∀ r : ℝ, 1 < r → ∫ x, φ x ∂νV ≤ r * ∑ p ∈ s, ∫ x, φ x ∂(ν p) := fun r hr ↦ by
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hrε : Tendsto (fun k ↦ r * ε k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hε_lim.const_mul r)
        (Eventually.of_forall fun k ↦ mul_pos hr_pos (hε_pos k))
    have hstep (k : ℕ) : ∫ x, φ x ∂(collarScaledMeasure Ω μ V (ε k)) ≤
        ∑ p ∈ s, r * ∫ x, φ x ∂(collarScaledMeasure Ω μ (openCube (a p) (b p)) (r * ε k)) := by
      have hk_pos := hε_pos k
      have hk_inv : 0 ≤ (ε k)⁻¹ := inv_nonneg.mpr hk_pos.le
      have hrk_pos : 0 < r * ε k := mul_pos hr_pos hk_pos
      rw [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal hk_inv]
      have hsub_V : Ω ∩ (V \ closure (parallelSet V (ε k))) ⊆
          (V \ W) ∪ ⋃ p ∈ s, (Ω ∩ (openCube (a p) (b p) \
            closure (parallelSet (openCube (a p) (b p)) (r * ε k)))) := by
        rintro x ⟨hxΩ, hxV, hxnotcl⟩
        by_cases hxW : x ∈ W
        · right
          have hx_nparW : x ∉ parallelSet W (ε k) := fun hpW ↦
            hxnotcl (subset_closure (parallelSet_mono_open hW_open hV_open hWV hk_pos hpW))
          obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxW
          have hxp_npar : x ∉ parallelSet (openCube (a p) (b p)) (ε k) := fun hpp ↦
            hx_nparW (parallelSet_mono_open (isOpen_openCube _ _) hW_open
              (subset_biUnion_of_mem (u := fun q ↦ openCube (a q) (b q)) hp) hk_pos hpp)
          refine mem_biUnion hp ⟨hxΩ, hxp, ?_⟩
          have hlt_rk : ENNReal.ofReal (ε k) < ENNReal.ofReal (r * ε k) :=
            (ENNReal.ofReal_lt_ofReal_iff hrk_pos).mpr (lt_mul_of_one_lt_left hk_pos hr)
          have hle_ed : Metric.infEDist x (frontier (openCube (a p) (b p))) ≤
              ENNReal.ofReal (ε k) := not_lt.mp fun hgt ↦
            hxp_npar (by rw [parallelSet_of_pos _ hk_pos]; exact ⟨hxp, hgt⟩)
          exact (setOf_infEDist_lt_subset_sdiff_closure_parallelSet _ hrk_pos
            ⟨hxp, hle_ed.trans_lt hlt_rk⟩).2
        · exact Or.inl ⟨hxV, hxW⟩
      have hm_p (p : ι) : MeasurableSet
          (Ω ∩ (openCube (a p) (b p) \
            closure (parallelSet (openCube (a p) (b p)) (r * ε k)))) :=
        hΩ.measurableSet.inter ((isOpen_openCube _ _).sdiff isClosed_closure).measurableSet
      have hm_u : MeasurableSet
          (⋃ p ∈ s, (Ω ∩ (openCube (a p) (b p) \
            closure (parallelSet (openCube (a p) (b p)) (r * ε k))))) :=
        s.measurableSet_biUnion fun p _ ↦ hm_p p
      have hint_union : ∫ x in Ω ∩ (V \ closure (parallelSet V (ε k))), φ x ∂μ ≤
          ∑ p ∈ s, ∫ x in Ω ∩ (openCube (a p) (b p) \
            closure (parallelSet (openCube (a p) (b p)) (r * ε k))), φ x ∂μ := by
        have h1 := setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
          (Eventually.of_forall hsub_V)
        have h2 : ∫ x in (V \ W) ∪ ⋃ p ∈ s, (Ω ∩ (openCube (a p) (b p) \
              closure (parallelSet (openCube (a p) (b p)) (r * ε k)))), φ x ∂μ ≤
            ∫ x in ⋃ p ∈ s, (Ω ∩ (openCube (a p) (b p) \
              closure (parallelSet (openCube (a p) (b p)) (r * ε k)))), φ x ∂μ := by
          rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
            (hm_u.diff (hV_open.measurableSet.diff hW_open.measurableSet))
            hφ_int.integrableOn hφ_int.integrableOn,
            setIntegral_measure_zero _ hVW_null, zero_add]
          exact setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
            (Eventually.of_forall sdiff_subset)
        have h3 : ∀ t : Finset ι,
            ∫ x in ⋃ p ∈ t, (Ω ∩ (openCube (a p) (b p) \
              closure (parallelSet (openCube (a p) (b p)) (r * ε k)))), φ x ∂μ ≤
              ∑ p ∈ t, ∫ x in Ω ∩ (openCube (a p) (b p) \
                closure (parallelSet (openCube (a p) (b p)) (r * ε k))), φ x ∂μ := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | insert p t hpt iht =>
            have hmt : MeasurableSet (⋃ q ∈ t, (Ω ∩ (openCube (a q) (b q) \
                closure (parallelSet (openCube (a q) (b q)) (r * ε k))))) :=
              t.measurableSet_biUnion fun q _ ↦ hm_p q
            rw [Finset.set_biUnion_insert, ← Set.union_sdiff_self,
              setIntegral_union disjoint_sdiff_self_right (hmt.diff (hm_p p))
                hφ_int.integrableOn hφ_int.integrableOn, Finset.sum_insert hpt]
            exact add_le_add le_rfl ((setIntegral_mono_set hφ_int.integrableOn (ae_of_all _ hφ_nn)
              (Eventually.of_forall sdiff_subset)).trans iht)
        exact h1.trans (h2.trans (h3 s))
      refine (mul_le_mul_of_nonneg_left hint_union hk_inv).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [collarScaledMeasure_def, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hrk_pos.le), ← mul_assoc, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hsum_lim : Tendsto (fun k ↦ ∑ p ∈ s,
        r * ∫ x, φ x ∂(collarScaledMeasure Ω μ (openCube (a p) (b p)) (r * ε k))) atTop
        (𝓝 (r * ∑ p ∈ s, ∫ x, φ x ∂(ν p))) := by
      rw [Finset.mul_sum]
      have hs_lim : ∀ u : Finset ι, u ⊆ s → Tendsto (fun k ↦ ∑ p ∈ u,
          r * ∫ x, φ x ∂(collarScaledMeasure Ω μ (openCube (a p) (b p)) (r * ε k))) atTop
          (𝓝 (∑ p ∈ u, r * ∫ x, φ x ∂(ν p))) := fun u hu ↦ by
        induction u using Finset.induction_on with
        | empty => simp
        | insert p u hpu ihu =>
          simp_rw [Finset.sum_insert hpu]
          exact ((((hν_nhds p (hu (Finset.mem_insert_self p u))).comp_tendsto hrε).tendsto_integral
            hφ hc hsφ).const_mul r).add (ihu (Finset.subset_insert p u |>.trans hu))
      exact hs_lim s subset_rfl
    exact le_of_tendsto_of_tendsto (hweak.tendsto_integral hφ hc hsφ) hsum_lim
      (Eventually.of_forall hstep)
  have htend_one : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * ∑ p ∈ s, ∫ x, φ x ∂(ν p))
      atTop (𝓝 (∑ p ∈ s, ∫ x, φ x ∂(ν p))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const _
  exact ge_of_tendsto htend_one (Eventually.of_forall fun m ↦
    hscale_le (1 + 1 / ((m : ℝ) + 1))
      (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]))

private lemma signedMeasure_finset_sum_apply_local {ι : Type*} (s : Finset ι) (τ : ι → SignM n)
    (B : Set (Euc (Fin n))) : (∑ i ∈ s, τ i) B = ∑ i ∈ s, τ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]

private lemma restrict_cubeOpenFace_openCube_eq {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (j : Fin n) (side : Bool) :
    (cauchyFluxMeasure Ω ℱ (openCube a b)).restrict (cubeOpenFace a b (j, side)) =
      if side then
        -(extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j (b j))).restrict
          (cubeOpenFace a b (j, true))
      else
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j (a j))).restrict
          (cubeOpenFace a b (j, false)) := by
  have hm := cauchyFluxMeasure_openCube_eq_sum_pos_faces hℱ hab hQΩ hgoodK hskel
  have hF_m : MeasurableSet (cubeOpenFace a b (j, side)) := measurableSet_cubeOpenFace a b _
  have hdisj_other {i : Fin n} (hij : i ≠ j) (d : ℝ) (hd : d = a i ∨ d = b i) :
      (cubeOpenFace a b (j, side)) ∩ (frontier (openCube a b) ∩ coordHyperplane i d) = ∅ := by
    ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hyF, _, hyd⟩
    rw [cubeOpenFace_eq_setOf hab j side] at hyF
    rw [mem_coordHyperplane] at hyd
    have hio := hyF.2 i hij
    rcases hd with rfl | rfl <;> linarith [hio.1, hio.2]
  ext B hB
  rw [VectorMeasure.restrict_apply _ hF_m hB, hm, signedMeasure_finset_sum_apply_local,
    Finset.sum_eq_single j]
  · cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, _root_.sub_apply]
      rw [VectorMeasure.restrict_apply _
          (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j (a j)))
          (hB.inter (measurableSet_cubeOpenFace a b (j, false))),
        VectorMeasure.restrict_apply _
          (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j (b j)))
          (hB.inter (measurableSet_cubeOpenFace a b (j, false))),
        VectorMeasure.restrict_apply _ (measurableSet_cubeOpenFace a b (j, false)) hB]
      have hsub : B ∩ cubeOpenFace a b (j, false) ⊆
          frontier (openCube a b) ∩ coordHyperplane j (a j) := fun y ⟨_, hyF⟩ ↦ by
        rw [cubeOpenFace_def] at hyF; exact ⟨hyF.1.1, hyF.2⟩
      have hemp : (B ∩ cubeOpenFace a b (j, false)) ∩
          (frontier (openCube a b) ∩ coordHyperplane j (b j)) = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hyF⟩, _, hyb⟩
        rw [cubeOpenFace_eq_setOf hab j false] at hyF
        rw [mem_coordHyperplane] at hyb
        exact (hab j).ne (hyF.1.symm.trans hyb)
      rw [inter_eq_left.mpr hsub, hemp, VectorMeasure.empty, sub_zero]
    · simp only [↓reduceIte, _root_.neg_apply, _root_.sub_apply]
      rw [VectorMeasure.restrict_apply _
          (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j (a j)))
          (hB.inter (measurableSet_cubeOpenFace a b (j, true))),
        VectorMeasure.restrict_apply _
          (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j (b j)))
          (hB.inter (measurableSet_cubeOpenFace a b (j, true))),
        VectorMeasure.restrict_apply _ (measurableSet_cubeOpenFace a b (j, true)) hB]
      have hsub : B ∩ cubeOpenFace a b (j, true) ⊆
          frontier (openCube a b) ∩ coordHyperplane j (b j) := fun y ⟨_, hyF⟩ ↦ by
        rw [cubeOpenFace_def] at hyF; exact ⟨hyF.1.1, hyF.2⟩
      have hemp : (B ∩ cubeOpenFace a b (j, true)) ∩
          (frontier (openCube a b) ∩ coordHyperplane j (a j)) = ∅ := by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hyF⟩, _, hya⟩
        rw [cubeOpenFace_eq_setOf hab j true] at hyF
        rw [mem_coordHyperplane] at hya
        exact (hab j).ne (hya.symm.trans hyF.1)
      rw [hemp, inter_eq_left.mpr hsub, VectorMeasure.empty, zero_sub]
  · intro i _ hij
    rw [_root_.sub_apply,
      VectorMeasure.restrict_apply _
        (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane i _))
        (hB.inter hF_m),
      VectorMeasure.restrict_apply _
        (isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane i _))
        (hB.inter hF_m),
      inter_assoc, hdisj_other hij (a i) (Or.inl rfl), inter_empty, VectorMeasure.empty,
      inter_assoc, hdisj_other hij (b i) (Or.inr rfl), inter_empty, VectorMeasure.empty, sub_self]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma goodCubeUnion_flux_eq_sum_elementary {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ' : Measure (Euc (Fin n))} {ℱ' : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ' : IsCauchyFlux Ω σ μ' ℱ') {G : Fin n → Finset ℝ}
    (refined : Finset ((Fin n → ℚ) × (Fin n → ℚ))) (x₀ : Euc (Fin n))
    (href_lt : ∀ p ∈ refined, ∀ i : Fin n, p.1 i < p.2 i)
    (href_grid : ∀ p ∈ refined, ∀ i : Fin n,
      x₀.ofLp i + (p.1 i : ℝ) ∈ G i ∧ x₀.ofLp i + (p.2 i : ℝ) ∈ G i ∧
      ∀ g ∈ G i, ¬ (x₀.ofLp i + (p.1 i : ℝ) < g ∧ g < x₀.ofLp i + (p.2 i : ℝ)))
    (href_cc : ∀ p ∈ refined, IsCompactlyContained
      (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))) Ω)
    (href_goodK : ∀ p ∈ refined, ∀ i : Fin n,
      x₀.ofLp i + (p.1 i : ℝ) ∉ badHyperplaneSetK Ω σ μ' i ∧
      x₀.ofLp i + (p.2 i : ℝ) ∉ badHyperplaneSetK Ω σ μ' i)
    (href_skel : ∀ p ∈ refined, HasNullCubeTwoSkeleton Ω μ'
      (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ)))
    (hdisj : (refined : Set ((Fin n → ℚ) × (Fin n → ℚ))).PairwiseDisjoint
      (fun p ↦ openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ)))) :
    let V := interior (⋃ p ∈ refined,
      closure (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))))
    cauchyFluxMeasure Ω ℱ' V = ∑ p ∈ refined, cauchyFluxMeasure Ω ℱ'
      (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))) ∧
    complementCauchyFluxMeasure Ω ℱ' V = ∑ p ∈ refined, complementCauchyFluxMeasure Ω ℱ'
      (openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))) := by
  dsimp only; classical
  let _ := hℱ'.isFiniteMeasure_mu
  have hΩ := hℱ'.isOpen_domain
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  let Qp := fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦ openCube (a p) (b p)
  have hab (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) (i : Fin n) : a p i < b p i := by
    dsimp [a, b]; linarith [show (p.1 i : ℝ) < p.2 i by exact_mod_cast href_lt p hp i]
  have hgoodMu (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) (i : Fin n) :
      a p i ∉ badHyperplaneSetMu Ω μ' i ∧ b p i ∉ badHyperplaneSetMu Ω μ' i :=
    ⟨fun hm ↦ (href_goodK p hp i).1
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ' i (Or.inl hm)),
      fun hm ↦ (href_goodK p hp i).2
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ' i (Or.inl hm))⟩
  let V := interior (⋃ p ∈ refined, closure (Qp p))
  rcases refined.eq_empty_or_nonempty with rfl | href_ne
  · have h0_in : cauchyFluxMeasure Ω ℱ' ∅ = 0 := by
      ext B hB
      have hemp_ad : (∅ : Set (Euc (Fin n))) ∈ adaptedOpenClass Ω μ' :=
        mem_adaptedOpenClass.mpr ⟨isOpen_empty, isCompactlyContained_empty Ω,
          by rw [collarLimInf_eq_liminf_sdiff_parallelSet]; simp⟩
      rw [cauchyFluxMeasure_apply_eq_inter_frontier hℱ' hemp_ad hB]
      simpa using hℱ'.apply_empty hemp_ad
    have h0_out : complementCauchyFluxMeasure Ω ℱ' ∅ = 0 := by
      obtain ⟨δ, ⟨hδ_pos, _⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
        (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ'.isMeasureConcentratedOn_mu)
        le_rfl zero_lt_one
      have hVc : (closure (∅ : Set (Euc (Fin n))))ᶜ ∈ globalAdaptedOpenClass Ω μ' := by
        rw [closure_empty, compl_empty]
        exact mem_globalAdaptedOpenClass.mpr ⟨isOpen_univ,
          by rw [collarLimInf_eq_liminf_sdiff_parallelSet]; simp [parallelSet_univ]⟩
      rw [(complementCauchyFluxMeasure_eq_restrict hℱ' (isCompactlyContained_empty Ω) hVc hδ_pos
        (isCompactlyContained_empty _) hE_str).2, frontier_empty]
      ext B hB; simp
    simp [h0_in, h0_out]
  have hclV : closure V = ⋃ p ∈ refined, closure (Qp p) :=
    closure_interior_biUnion_closure_openCube refined
  have hV_open : IsOpen V := isOpen_interior
  have hVΩ : IsCompactlyContained V Ω := isCompactlyContained_iff.mpr
    ⟨hclV ▸ refined.isCompact_biUnion fun p hp ↦ (href_cc p hp).isCompact_closure,
      hclV ▸ iUnion₂_subset fun p hp ↦ (href_cc p hp).closure_subset⟩
  let W := ⋃ p ∈ refined, Qp p
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_openCube _ _
  have hWV : W ⊆ V := interior_maximal (iUnion₂_mono fun _ _ ↦ subset_closure) hW_open
  have hfrV_sub : frontier V ⊆ ⋃ p ∈ refined, frontier (Qp p) := by
    rw [hV_open.frontier_eq]
    intro x ⟨hxcl, hxnV⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hclV ▸ hxcl)
    refine mem_biUnion hp ?_
    rw [(isOpen_openCube (a p) (b p)).frontier_eq]
    exact ⟨hxp, fun hx_op ↦ hxnV (hWV (mem_biUnion hp hx_op))⟩
  have hV_ad : V ∈ adaptedOpenClass Ω μ' := by
    have hVW_null : μ' (V \ W) = 0 := by
      have hsub : V \ W ⊆ ⋃ p ∈ refined, frontier (Qp p) := fun x ⟨hxV, hxnW⟩ ↦ by
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (interior_subset hxV)
        exact mem_biUnion hp ((isOpen_openCube (a p) (b p)).frontier_eq.symm ▸
          ⟨hxp, fun hx_op ↦ hxnW (mem_biUnion hp hx_op)⟩)
      exact measure_mono_null hsub ((measure_biUnion_null_iff refined.countable_toSet).mpr
        fun p hp ↦ mu_frontier_openCube_eq_zero (hab p hp) (href_cc p hp) (hgoodMu p hp))
    have hW_str : W ∈ strongAdaptedOpenClass Ω μ' := by
      suffices ∀ s : Finset ((Fin n → ℚ) × (Fin n → ℚ)), s ⊆ refined →
          (⋃ p ∈ s, Qp p) ∈ strongAdaptedOpenClass Ω μ' from this refined subset_rfl
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        have hemp : (⋃ p ∈ (∅ : Finset _), Qp p) = ∅ := by simp
        rw [hemp]
        exact mem_strongAdaptedOpenClass.mpr ⟨isOpen_empty, isCompactlyContained_empty Ω,
          by rw [collarLimSup_eq_limsup_sdiff_parallelSet]; simp⟩
      | insert p s hps ih =>
        have hp_ref := hs (Finset.mem_insert_self p s)
        rw [Finset.set_biUnion_insert]
        exact union_mem_strongAdaptedOpenClass
          (openCube_mem_strongAdaptedOpenClass hΩ (href_cc p hp_ref) (hgoodMu p hp_ref))
          (ih (Finset.subset_insert p s |>.trans hs))
    refine strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ'
      (mem_strongAdaptedOpenClass.mpr ⟨hV_open, hVΩ, ?_⟩)
    rw [collarLimSup_eq_limsup_sdiff_parallelSet]
    have hW_lt := (mem_strongAdaptedOpenClass.mp hW_str).2.2
    rw [collarLimSup_eq_limsup_sdiff_parallelSet] at hW_lt
    refine (Filter.limsup_le_limsup ?_).trans_lt hW_lt
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_le_mul_right ?_ _
    have hsub : V \ parallelSet V ε ⊆ (V \ W) ∪ (W \ parallelSet W ε) := fun x ⟨hxV, hxn⟩ ↦
      if hxW : x ∈ W then Or.inr ⟨hxW, fun hpW ↦ hxn (parallelSet_mono_open hW_open hV_open hWV
        hε hpW)⟩ else Or.inl ⟨hxV, hxW⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hVW_null, zero_add]))
  have hVc_ad : (closure V)ᶜ ∈ globalAdaptedOpenClass Ω μ' := by
    refine globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ' ?_
    rw [hclV, Set.compl_iUnion₂]
    suffices ∀ s : Finset ((Fin n → ℚ) × (Fin n → ℚ)), s ⊆ refined →
        (⋂ p ∈ s, (closure (Qp p))ᶜ) ∈ globalStrongAdaptedOpenClass Ω μ' from
      this refined subset_rfl
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have huniv : (⋂ p ∈ (∅ : Finset _), (closure (Qp p))ᶜ) = univ := by simp
      rw [huniv]
      exact mem_globalStrongAdaptedOpenClass.mpr ⟨isOpen_univ,
        by rw [collarLimSup_eq_limsup_sdiff_parallelSet]; simp [parallelSet_univ]⟩
    | insert p s hps ih =>
      have hp_ref := hs (Finset.mem_insert_self p s)
      rw [Finset.set_biInter_insert]
      exact inter_mem_globalStrongAdaptedOpenClass
        (compl_closure_openCube_mem_globalStrongAdaptedOpenClass hΩ (hab p hp_ref)
          (href_cc p hp_ref) (hgoodMu p hp_ref))
        (ih (Finset.subset_insert p s |>.trans hs))
  let S₂ := ⋃ q ∈ refined, cubeTwoSkeleton (a q) (b q)
  have hS₂_m : MeasurableSet S₂ :=
    refined.measurableSet_biUnion fun _ _ ↦ measurableSet_cubeTwoSkeleton _ _
  have hcol_S₂ (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :
      cubeCollarLimit Ω μ' (a p) (b p) S₂ = 0 := by
    have hconc := isMeasureConcentratedOn_cubeCollarLimit Ω μ' (a p) (b p)
    have hsub : S₂ ∩ frontier (Qp p) ⊆ cubeTwoSkeleton (a p) (b p) := by
      rintro x ⟨hxS₂, hxfr⟩
      by_contra hnsk
      have hx_diff : x ∈ ⋃ side ∈ (Finset.univ : Finset (Fin n × Bool)),
          cubeOpenFace (a p) (b p) side := by
        rw [biUnion_cubeOpenFace_eq (hab p hp)]; exact ⟨hxfr, hnsk⟩
      obtain ⟨side, _, hxface⟩ := mem_iUnion₂.mp hx_diff
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxS₂
      exact disjoint_left.mp (openFace_disjoint_grid_twoSkeleton (hab p hp)
        (fun i ↦ (href_grid p hp i).2.2) (fun i ↦ (href_grid q hq i).1)
        (fun i ↦ (href_grid q hq i).2.1) side) hxface hxq
    have h1 : cubeCollarLimit Ω μ' (a p) (b p) S₂ ≤
        cubeCollarLimit Ω μ' (a p) (b p) (S₂ ∩ frontier (Qp p)) +
          cubeCollarLimit Ω μ' (a p) (b p) (frontier (Qp p))ᶜ :=
      (measure_mono fun x hx ↦
        if h : x ∈ frontier (Qp p) then Or.inl ⟨hx, h⟩ else Or.inr h).trans (measure_union_le _ _)
    rw [isMeasureConcentratedOn_iff.mp hconc, add_zero] at h1
    exact nonpos_iff_eq_zero.mp (h1.trans ((measure_mono hsub).trans_eq
      (cubeCollarLimit_cubeTwoSkeleton (href_skel p hp))))
  have hFV_S₂ : (cauchyFluxMeasure Ω ℱ' V).variation S₂ = 0 := by
    obtain ⟨νV, hνV⟩ := exists_isCollarWeakStarLimit (mem_adaptedOpenClass_iff_global.mp hV_ad).2
    have hle := (variation_cauchyFluxMeasure_le hℱ' hV_ad hνV S₂).trans
      (collarWeakStarLimit_goodCubeUnion_le_sum hΩ refined hab href_cc hgoodMu href_skel hνV S₂)
    have hsum0 : (∑ p ∈ refined, cubeCollarLimit Ω μ' (a p) (b p)) S₂ = 0 := by
      have happ : ∀ s : Finset ((Fin n → ℚ) × (Fin n → ℚ)),
          (∑ p ∈ s, cubeCollarLimit Ω μ' (a p) (b p)) S₂ =
            ∑ p ∈ s, cubeCollarLimit Ω μ' (a p) (b p) S₂ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert p t hpt ih => rw [Finset.sum_insert hpt, add_apply, ih, Finset.sum_insert hpt]
      rw [happ]; exact Finset.sum_eq_zero fun p hp ↦ hcol_S₂ p hp
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hsum0)
  have hFVc_S₂ : (complementCauchyFluxMeasure Ω ℱ' V).variation S₂ = 0 := by
    obtain ⟨νVc, hνVc⟩ := exists_isCollarWeakStarLimit hVc_ad
    obtain ⟨ε, hε_pos, hε_lim, hweak⟩ := isCollarWeakStarLimit_iff.mp hνVc
    have heps_nhds : Tendsto ε atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
        (Eventually.of_forall hε_pos)
    have hinter : (⋂ p ∈ refined, (closure (Qp p))ᶜ) = (closure V)ᶜ := by
      rw [hclV, Set.compl_iUnion₂]
    have hnhds_p (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :=
      tendstoWeakStarOn_compl_closure_openCube hΩ (hab p hp) (href_cc p hp) (hgoodMu p hp)
        (href_skel p hp)
    have hνVc_S₂ : νVc S₂ = 0 := by
      have hle := collarWeakStarLimit_biInter_le_sum hΩ href_ne
        (fun _ _ ↦ isClosed_closure.isOpen_compl)
        (fun p ↦ cubeCollarLimit Ω μ' (a p) (b p)) hε_pos hε_lim (hinter.symm ▸ hweak)
        (fun p hp ↦ (hnhds_p p hp).comp_tendsto heps_nhds) (fun p hp ↦ Or.inr (hnhds_p p hp)) S₂
      refine nonpos_iff_eq_zero.mp (hle.trans ?_)
      refine (Finset.sum_le_sum fun _ _ ↦ measure_mono
        (inter_subset_left.trans inter_subset_left)).trans_eq ?_
      exact Finset.sum_eq_zero fun p hp ↦ hcol_S₂ p hp
    exact nonpos_iff_eq_zero.mp
      ((variation_complementCauchyFluxMeasure_le hℱ' hVΩ hVc_ad hνVc S₂).trans_eq hνVc_S₂)
  have hFQ_S₂ (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :
      (cauchyFluxMeasure Ω ℱ' (Qp p)).variation S₂ = 0 ∧
        (complementCauchyFluxMeasure Ω ℱ' (Qp p)).variation S₂ = 0 := by
    have hQ_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ'
      (openCube_mem_strongAdaptedOpenClass hΩ (href_cc p hp) (hgoodMu p hp))
    have hνQ := IsCollarWeakStarLimit.of_tendstoWeakStarOn_nhdsWithin
      (tendstoWeakStarOn_openCube hΩ (hab p hp) (href_cc p hp) (hgoodMu p hp) (href_skel p hp))
    have h1 : (cauchyFluxMeasure Ω ℱ' (Qp p)).variation S₂ = 0 :=
      nonpos_iff_eq_zero.mp ((variation_cauchyFluxMeasure_le hℱ' hQ_ad hνQ S₂).trans_eq
        (hcol_S₂ p hp))
    have hneg := cauchyFluxMeasure_openCube_eq_neg_complement hℱ' (hab p hp) (href_cc p hp)
      (href_goodK p hp) (href_skel p hp)
    have h2 : (complementCauchyFluxMeasure Ω ℱ' (Qp p)).variation S₂ = 0 := by
      have : complementCauchyFluxMeasure Ω ℱ' (Qp p) = -cauchyFluxMeasure Ω ℱ' (Qp p) := by
        rw [hneg, neg_neg]
      rw [this, VectorMeasure.variation_neg]; exact h1
    exact ⟨h1, h2⟩
  obtain ⟨δ₀, hδ₀, hsub_δ₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hVΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ'.isMeasureConcentratedOn_mu) le_rfl hδ₀
  let E_δ := exhaustionDomain Ω δ
  have hVE_δ : IsCompactlyContained V E_δ := hsub_δ₀ δ hδ_pos hδ_lt.le
  have hQE_δ (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :
      IsCompactlyContained (Qp p) E_δ :=
    isCompactlyContained_iff.mpr ⟨(href_cc p hp).isCompact_closure,
      (subset_biUnion_of_mem (u := fun q ↦ closure (Qp q)) hp).trans
        (hclV.symm.trans_subset hVE_δ.closure_subset)⟩
  obtain ⟨η_E, hη_E_pos, hη_E_sub⟩ := hVΩ.isCompact_closure.exists_thickening_subset_open
    (isOpen_exhaustionDomain hΩ δ) hVE_δ.closure_subset
  have hface_restrict (p₀ : (Fin n → ℚ) × (Fin n → ℚ)) (hp₀ : p₀ ∈ refined)
      (s₀ : Fin n × Bool) :
      (cauchyFluxMeasure Ω ℱ' V).restrict (cubeOpenFace (a p₀) (b p₀) s₀) =
        ∑ q ∈ refined,
          (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict (cubeOpenFace (a p₀) (b p₀) s₀) ∧
      (complementCauchyFluxMeasure Ω ℱ' V).restrict (cubeOpenFace (a p₀) (b p₀) s₀) =
        ∑ q ∈ refined,
          (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict (cubeOpenFace (a p₀) (b p₀) s₀) := by
    rcases s₀ with ⟨j, side₀⟩
    let c : ℝ := if side₀ then b p₀ j else a p₀ j
    have hc_G : c ∈ G j := by
      cases side₀ <;> [exact (href_grid p₀ hp₀ j).1; exact (href_grid p₀ hp₀ j).2.1]
    let F₀ := cubeOpenFace (a p₀) (b p₀) (j, side₀)
    have hF₀_m : MeasurableSet F₀ := measurableSet_cubeOpenFace _ _ _
    let gaps : Finset ℝ :=
      ((G j ×ˢ G j).filter (fun uv : ℝ × ℝ ↦ uv.1 < uv.2)).image (fun uv ↦ uv.2 - uv.1)
    have hgaps_pos : ∀ d ∈ gaps, 0 < d := fun d hd ↦ by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hd
      exact sub_pos.mpr (Finset.mem_filter.mp huv).2
    let minGap : ℝ := if hg : gaps.Nonempty then gaps.min' hg else 1
    have hminGap_pos : 0 < minGap := by
      dsimp only [minGap]; split_ifs with hg
      · exact hgaps_pos _ (Finset.min'_mem gaps hg)
      · exact zero_lt_one
    have hminGap_le {u v : ℝ} (hu : u ∈ G j) (hv : v ∈ G j) (huv : u < v) : minGap ≤ v - u := by
      have hmem : v - u ∈ gaps := Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩
      dsimp only [minGap]; rw [dite_eq_left ⟨_, hmem⟩]; exact Finset.min'_le gaps _ hmem
    let κ : ℝ := min (minGap / 2) (min (η_E / 2) ((b p₀ j - a p₀ j) / 2))
    have hκ_pos : 0 < κ := lt_min (half_pos hminGap_pos)
      (lt_min (half_pos hη_E_pos) (half_pos (sub_pos.mpr (hab p₀ hp₀ j))))
    have hκ_gap : κ < minGap := (min_le_left _ _).trans_lt (half_lt_self hminGap_pos)
    have hκ_η : κ < η_E := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hη_E_pos)
    let A := openCube (Function.update (a p₀) j (c - κ)) (Function.update (b p₀) j (c + κ))
    have hA_open : IsOpen A := isOpen_openCube _ _
    have hA_Eδ : A ⊆ E_δ := by
      intro y hy; rw [mem_openCube] at hy
      let z : Euc (Fin n) := WithLp.toLp 2 (Function.update y.ofLp j c)
      have hz_cl : z ∈ closure (Qp p₀) := by
        rw [closure_openCube (hab p₀ hp₀), mem_closedCube]; intro i; by_cases hij : i = j
        · subst hij; simp only [z, Function.update_self, c]
          cases side₀ <;> simp [(hab p₀ hp₀ i).le]
        · have hyi := hy i; simp only [Function.update_of_ne hij] at hyi
          simp only [z, Function.update_of_ne hij]; exact Ioo_subset_Icc_self hyi
      have hdist : dist y z < η_E := by
        have hyz : y - z = (y.ofLp j - c) • EuclideanSpace.single j (1 : ℝ) := by
          ext i; by_cases hij : i = j
          · subst hij; simp [z, EuclideanSpace.single]
          · simp [z, hij, EuclideanSpace.single]
        have hyj := hy j; simp only [Function.update_self, mem_Ioo] at hyj
        rw [dist_eq_norm, hyz, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one,
          mul_one, Real.norm_eq_abs]
        exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans hκ_η
      exact hη_E_sub (Metric.mem_thickening_iff.mpr
        ⟨z, hclV.symm ▸ subset_biUnion_of_mem (u := fun q ↦ closure (Qp q)) hp₀ hz_cl, hdist⟩)
    have hA_Ω : A ⊆ Ω := hA_Eδ.trans (exhaustionDomain_subset_self Ω hδ_pos.le)
    have hF₀_sub_A : F₀ ⊆ A := fun y hy ↦ by
      dsimp only [F₀] at hy; rw [cubeOpenFace_eq_setOf (hab p₀ hp₀) j side₀] at hy
      refine mem_openCube.mpr fun i ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, mem_Ioo, hy.1]; exact ⟨by linarith, by linarith⟩
      · simp only [Function.update_of_ne hij]; exact hy.2 i hij
    let IsPosAdj := fun q : (Fin n → ℚ) × (Fin n → ℚ) ↦
      (∀ i : Fin n, i ≠ j → a q i = a p₀ i ∧ b q i = b p₀ i) ∧ a q j = c
    let IsNegAdj := fun q : (Fin n → ℚ) × (Fin n → ℚ) ↦
      (∀ i : Fin n, i ≠ j → a q i = a p₀ i ∧ b q i = b p₀ i) ∧ b q j = c
    have hcell_class (q : (Fin n → ℚ) × (Fin n → ℚ)) (hq : q ∈ refined) :
        (closure (Qp q) ∩ A).Nonempty → IsPosAdj q ∨ IsNegAdj q := by
      rintro ⟨y, hy_cl, hyA⟩
      rw [closure_openCube (hab q hq), mem_closedCube] at hy_cl; rw [mem_openCube] at hyA
      have hother (i : Fin n) (hij : i ≠ j) : a q i = a p₀ i ∧ b q i = b p₀ i := by
        have hyA_i := hyA i; simp only [Function.update_of_ne hij] at hyA_i
        have hy_ne_a : y.ofLp i ≠ a q i := fun heq ↦
          (href_grid p₀ hp₀ i).2.2 (a q i) (href_grid q hq i).1 (heq ▸ hyA_i)
        have hy_ne_b : y.ofLp i ≠ b q i := fun heq ↦
          (href_grid p₀ hp₀ i).2.2 (b q i) (href_grid q hq i).2.1 (heq ▸ hyA_i)
        have hy_q : y.ofLp i ∈ Ioo (a q i) (b q i) :=
          ⟨lt_of_le_of_ne (hy_cl i).1 hy_ne_a.symm, lt_of_le_of_ne (hy_cl i).2 hy_ne_b⟩
        exact eq_of_nonempty_Ioo_inter_grid (G := (G i : Set ℝ))
          (href_grid q hq i).1 (href_grid q hq i).2.1 (href_grid q hq i).2.2
          (href_grid p₀ hp₀ i).1 (href_grid p₀ hp₀ i).2.1 (href_grid p₀ hp₀ i).2.2
          ⟨y.ofLp i, hy_q, hyA_i⟩
      have hc_not_in : ¬ (a q j < c ∧ c < b q j) := (href_grid q hq j).2.2 c hc_G
      have hyA_j := hyA j; simp only [Function.update_self, mem_Ioo] at hyA_j
      have hy_cl_j := hy_cl j
      rcases not_and_or.mp hc_not_in with hle | hge
      · push Not at hle; left; refine ⟨hother, le_antisymm ?_ hle⟩
        by_contra! hlt; linarith [hminGap_le hc_G (href_grid q hq j).1 hlt, hyA_j.2, hy_cl_j.1]
      · push Not at hge; right; refine ⟨hother, le_antisymm hge ?_⟩
        by_contra! hlt; linarith [hminGap_le (href_grid q hq j).2.1 hc_G hlt, hyA_j.1, hy_cl_j.2]
    have hpos_uniq {q₁ q₂ : (Fin n → ℚ) × (Fin n → ℚ)} (hq₁ : q₁ ∈ refined) (hq₂ : q₂ ∈ refined)
        (h₁ : IsPosAdj q₁) (h₂ : IsPosAdj q₂) : q₁ = q₂ := by
      by_contra hne
      let mid_j := c + min (b q₁ j - c) (b q₂ j - c) / 2
      let m_pt : Euc (Fin n) := WithLp.toLp 2
        (Function.update (fun i ↦ (a p₀ i + b p₀ i) / 2) j mid_j)
      have hm_mem {q : (Fin n → ℚ) × (Fin n → ℚ)} (hq : q ∈ refined) (hadj : IsPosAdj q)
          (hmin_le : min (b q₁ j - c) (b q₂ j - c) ≤ b q j - c) : m_pt ∈ Qp q :=
        mem_openCube.mpr fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp only [m_pt, Function.update_self, hadj.2, mid_j, mem_Ioo]
            have hd₁ : 0 < b q₁ i - c := by rw [← h₁.2]; exact sub_pos.mpr (hab q₁ hq₁ i)
            have hd₂ : 0 < b q₂ i - c := by rw [← h₂.2]; exact sub_pos.mpr (hab q₂ hq₂ i)
            exact ⟨by linarith [lt_min hd₁ hd₂], by linarith [lt_min hd₁ hd₂, hmin_le]⟩
          · simp only [m_pt, Function.update_of_ne hij, (hadj.1 i hij).1, (hadj.1 i hij).2, mem_Ioo]
            exact ⟨by linarith [hab p₀ hp₀ i], by linarith [hab p₀ hp₀ i]⟩
      exact disjoint_left.mp (hdisj hq₁ hq₂ hne) (hm_mem hq₁ h₁ (min_le_left _ _))
        (hm_mem hq₂ h₂ (min_le_right _ _))
    have hneg_uniq {q₁ q₂ : (Fin n → ℚ) × (Fin n → ℚ)} (hq₁ : q₁ ∈ refined) (hq₂ : q₂ ∈ refined)
        (h₁ : IsNegAdj q₁) (h₂ : IsNegAdj q₂) : q₁ = q₂ := by
      by_contra hne
      let mid_j := c - min (c - a q₁ j) (c - a q₂ j) / 2
      let m_pt : Euc (Fin n) := WithLp.toLp 2
        (Function.update (fun i ↦ (a p₀ i + b p₀ i) / 2) j mid_j)
      have hm_mem {q : (Fin n → ℚ) × (Fin n → ℚ)} (hq : q ∈ refined) (hadj : IsNegAdj q)
          (hmin_le : min (c - a q₁ j) (c - a q₂ j) ≤ c - a q j) : m_pt ∈ Qp q :=
        mem_openCube.mpr fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp only [m_pt, Function.update_self, hadj.2, mid_j, mem_Ioo]
            have hd₁ : 0 < c - a q₁ i := by rw [← h₁.2]; exact sub_pos.mpr (hab q₁ hq₁ i)
            have hd₂ : 0 < c - a q₂ i := by rw [← h₂.2]; exact sub_pos.mpr (hab q₂ hq₂ i)
            exact ⟨by linarith [lt_min hd₁ hd₂, hmin_le], by linarith [lt_min hd₁ hd₂]⟩
          · simp only [m_pt, Function.update_of_ne hij, (hadj.1 i hij).1, (hadj.1 i hij).2, mem_Ioo]
            exact ⟨by linarith [hab p₀ hp₀ i], by linarith [hab p₀ hp₀ i]⟩
      exact disjoint_left.mp (hdisj hq₁ hq₂ hne) (hm_mem hq₁ h₁ (min_le_left _ _))
        (hm_mem hq₂ h₂ (min_le_right _ _))
    have hA_cl_pos {q : (Fin n → ℚ) × (Fin n → ℚ)} (hq : q ∈ refined) (hpos : IsPosAdj q) :
        A ∩ closure (Qp q) = A ∩ {y : Euc (Fin n) | c ≤ y.ofLp j} := by
      have hc_lt_bq : c + κ < b q j := by
        linarith [hminGap_le hc_G (href_grid q hq j).2.1 (hpos.2 ▸ hab q hq j)]
      rw [closure_openCube (hab q hq)]
      ext y; simp only [A, mem_inter_iff, mem_openCube, mem_closedCube, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hyA, hyq⟩ ↦ ⟨hyA, hpos.2 ▸ (hyq j).1⟩, fun ⟨hyA, hyc⟩ ↦ ⟨hyA, fun i ↦ ?_⟩⟩
      by_cases hij : i = j
      · subst hij; have hyAj := hyA i; simp only [Function.update_self, mem_Ioo] at hyAj
        exact ⟨hpos.2.symm ▸ hyc, by linarith [hyAj.2]⟩
      · have hyAi := hyA i; simp only [Function.update_of_ne hij] at hyAi
        rw [(hpos.1 i hij).1, (hpos.1 i hij).2]; exact Ioo_subset_Icc_self hyAi
    have hA_cl_neg {q : (Fin n → ℚ) × (Fin n → ℚ)} (hq : q ∈ refined) (hneg : IsNegAdj q) :
        A ∩ closure (Qp q) = A ∩ {y : Euc (Fin n) | y.ofLp j ≤ c} := by
      have haq_lt : a q j < c - κ := by
        linarith [hminGap_le (href_grid q hq j).1 hc_G (hneg.2 ▸ hab q hq j)]
      rw [closure_openCube (hab q hq)]
      ext y; simp only [A, mem_inter_iff, mem_openCube, mem_closedCube, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hyA, hyq⟩ ↦ ⟨hyA, hneg.2 ▸ (hyq j).2⟩, fun ⟨hyA, hyc⟩ ↦ ⟨hyA, fun i ↦ ?_⟩⟩
      by_cases hij : i = j
      · subst hij; have hyAj := hyA i; simp only [Function.update_self, mem_Ioo] at hyAj
        exact ⟨by linarith [hyAj.1], hneg.2.symm ▸ hyc⟩
      · have hyAi := hyA i; simp only [Function.update_of_ne hij] at hyAi
        rw [(hneg.1 i hij).1, (hneg.1 i hij).2]; exact Ioo_subset_Icc_self hyAi
    have hzero_nonadj {q : (Fin n → ℚ) × (Fin n → ℚ)} (hq : q ∈ refined)
        (hnpos : ¬ IsPosAdj q) (hnneg : ¬ IsNegAdj q) :
        (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ = 0 ∧
          (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ = 0 := by
      have hdisj_F₀ : Disjoint F₀ (frontier (Qp q)) := by
        rw [disjoint_left]; intro y hyF₀ hyfr
        exact (hcell_class q hq ⟨y, frontier_subset_closure hyfr, hF₀_sub_A hyF₀⟩).elim hnpos hnneg
      have h0 (τ : SignM n) (hconc : IsConcentratedOn τ (frontier (Qp q))) :
          τ.restrict F₀ = 0 := by
        ext B hB
        rw [VectorMeasure.restrict_apply _ hF₀_m hB, _root_.zero_apply]
        exact (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
          (isConcentratedOn_iff.mp hconc) (B ∩ F₀)
          (fun _ hx hfr ↦ disjoint_left.mp hdisj_F₀ hx.2 hfr) (hB.inter hF₀_m)
      exact ⟨h0 _ (isConcentratedOn_cauchyFluxMeasure Ω ℱ' (Qp q)),
        h0 _ (isConcentratedOn_complementCauchyFluxMeasure Ω ℱ' (Qp q))⟩
    have hsingle_adj {q₀ : (Fin n → ℚ) × (Fin n → ℚ)} (hq₀ : q₀ ∈ refined)
        (hother_non : ∀ q ∈ refined, q ≠ q₀ → ¬ IsPosAdj q ∧ ¬ IsNegAdj q) :
        (cauchyFluxMeasure Ω ℱ' V).restrict F₀ =
          ∑ q ∈ refined, (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ ∧
        (complementCauchyFluxMeasure Ω ℱ' V).restrict F₀ =
          ∑ q ∈ refined, (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ := by
      have hA_cl_eq : A ∩ closure V = A ∩ closure (Qp q₀) := by
        ext y; simp only [mem_inter_iff]
        refine ⟨fun ⟨hyA, hycl⟩ ↦ ⟨hyA, ?_⟩,
          fun ⟨hyA, hyq₀⟩ ↦ ⟨hyA, hclV.symm ▸ subset_biUnion_of_mem hq₀ hyq₀⟩⟩
        obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp (hclV ▸ hycl)
        by_cases hqq₀ : q = q₀
        · exact hqq₀ ▸ hyq
        · exact False.elim ((hcell_class q hq ⟨y, hyq, hyA⟩).elim
            (hother_non q hq hqq₀).1 (hother_non q hq hqq₀).2)
      have hAV_eq : A ∩ V = A ∩ Qp q₀ := by
        have hV_int : V = interior (closure V) := by rw [hclV]
        have hQ_int : Qp q₀ = interior (closure (Qp q₀)) := by
          rw [closure_openCube (hab q₀ hq₀), interior_closedCube]
        calc A ∩ V = interior A ∩ interior (closure V) := by rw [hA_open.interior_eq, ← hV_int]
          _ = interior (A ∩ closure V) := interior_inter.symm
          _ = interior (A ∩ closure (Qp q₀)) := by rw [hA_cl_eq]
          _ = interior A ∩ interior (closure (Qp q₀)) := interior_inter
          _ = A ∩ Qp q₀ := by rw [hA_open.interior_eq, ← hQ_int]
      have hAW_eq : A ∩ (E_δ \ closure V) = A ∩ (E_δ \ closure (Qp q₀)) := by
        ext y; simp only [mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hyA, hyE, hyn⟩ ↦ ⟨hyA, hyE,
            fun hyc ↦ hyn (((Set.ext_iff.mp hA_cl_eq y).mpr ⟨hyA, hyc⟩).2)⟩,
          fun ⟨hyA, hyE, hyn⟩ ↦ ⟨hyA, hyE,
            fun hyc ↦ hyn (((Set.ext_iff.mp hA_cl_eq y).mp ⟨hyA, hyc⟩).2)⟩⟩
      have hQq₀_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ'
        (openCube_mem_strongAdaptedOpenClass hΩ (href_cc q₀ hq₀) (hgoodMu q₀ hq₀))
      have hQq₀c_ad := globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ'
        (compl_closure_openCube_mem_globalStrongAdaptedOpenClass hΩ (hab q₀ hq₀) (href_cc q₀ hq₀)
          (hgoodMu q₀ hq₀))
      have hloc_in := cauchyFluxMeasure_restrict_open_eq hℱ' hV_ad hQq₀_ad hA_open hA_Ω hAV_eq
      have hloc_out := cauchyFluxMeasure_restrict_open_eq hℱ'
        (exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hVc_ad hE_str)
        (exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hQq₀c_ad hE_str)
        hA_open hA_Ω hAW_eq
      have hAm : MeasurableSet A := hA_open.measurableSet
      have hEm : MeasurableSet E_δ := (isOpen_exhaustionDomain hΩ δ).measurableSet
      have hin_F₀ : (cauchyFluxMeasure Ω ℱ' V).restrict F₀ =
          (cauchyFluxMeasure Ω ℱ' (Qp q₀)).restrict F₀ := by
        ext B hB
        have hBF_A : B ∩ F₀ ⊆ A := inter_subset_right.trans hF₀_sub_A
        rw [VectorMeasure.restrict_apply _ hF₀_m hB, VectorMeasure.restrict_apply _ hF₀_m hB,
          ← VectorMeasure.restrict_eq_self _ hAm (hB.inter hF₀_m) hBF_A, hloc_in,
          VectorMeasure.restrict_eq_self _ hAm (hB.inter hF₀_m) hBF_A]
      have hout_F₀ : (complementCauchyFluxMeasure Ω ℱ' V).restrict F₀ =
          (complementCauchyFluxMeasure Ω ℱ' (Qp q₀)).restrict F₀ := by
        rw [(complementCauchyFluxMeasure_eq_restrict hℱ' hVΩ hVc_ad hδ_pos hVE_δ hE_str).1,
          (complementCauchyFluxMeasure_eq_restrict hℱ' (href_cc q₀ hq₀) hQq₀c_ad hδ_pos
            (hQE_δ q₀ hq₀) hE_str).1]
        ext B hB
        have hBF_A : B ∩ F₀ ⊆ A := inter_subset_right.trans hF₀_sub_A
        have hBF_E : B ∩ F₀ ⊆ E_δ := hBF_A.trans hA_Eδ
        rw [VectorMeasure.restrict_apply _ hF₀_m hB, VectorMeasure.restrict_apply _ hF₀_m hB,
          VectorMeasure.restrict_eq_self _ hEm (hB.inter hF₀_m) hBF_E,
          VectorMeasure.restrict_eq_self _ hEm (hB.inter hF₀_m) hBF_E,
          ← VectorMeasure.restrict_eq_self _ hAm (hB.inter hF₀_m) hBF_A, hloc_out,
          VectorMeasure.restrict_eq_self _ hAm (hB.inter hF₀_m) hBF_A]
      rw [Finset.sum_eq_single q₀
          (fun q hq hne ↦ (hzero_nonadj hq (hother_non q hq hne).1 (hother_non q hq hne).2).1)
          (fun h ↦ absurd hq₀ h),
        Finset.sum_eq_single q₀
          (fun q hq hne ↦ (hzero_nonadj hq (hother_non q hq hne).1 (hother_non q hq hne).2).2)
          (fun h ↦ absurd hq₀ h)]
      exact ⟨hin_F₀, hout_F₀⟩
    have hex_one : (∃ q ∈ refined, IsPosAdj q) ∨ (∃ q ∈ refined, IsNegAdj q) := by
      cases side₀
      · exact Or.inl ⟨p₀, hp₀, fun _ _ ↦ ⟨rfl, rfl⟩, rfl⟩
      · exact Or.inr ⟨p₀, hp₀, fun _ _ ↦ ⟨rfl, rfl⟩, rfl⟩
    by_cases h_pos : ∃ q ∈ refined, IsPosAdj q
    · obtain ⟨qp, hqp, hpos_qp⟩ := h_pos
      by_cases h_neg : ∃ q ∈ refined, IsNegAdj q
      · obtain ⟨qm, hqm, hneg_qm⟩ := h_neg
        have hqp_ne_qm : qp ≠ qm := by rintro rfl; linarith [hab qp hqp j, hpos_qp.2, hneg_qm.2]
        have hA_sub_clV : A ⊆ closure V := fun y hyA ↦ by
          rw [hclV]
          rcases le_total c (y.ofLp j) with hle | hle
          · exact subset_biUnion_of_mem (u := fun q ↦ closure (Qp q)) hqp
              (((Set.ext_iff.mp (hA_cl_pos hqp hpos_qp) y).mpr ⟨hyA, hle⟩).2)
          · exact subset_biUnion_of_mem (u := fun q ↦ closure (Qp q)) hqm
              (((Set.ext_iff.mp (hA_cl_neg hqm hneg_qm) y).mpr ⟨hyA, hle⟩).2)
        have hA_sub_V : A ⊆ V := interior_maximal (hclV ▸ hA_sub_clV) hA_open
        have hFV_0 : (cauchyFluxMeasure Ω ℱ' V).restrict F₀ = 0 := by
          ext B hB; rw [VectorMeasure.restrict_apply _ hF₀_m hB, _root_.zero_apply]
          exact (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
            (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ' V)) (B ∩ F₀)
            (fun _ hx hfr ↦ (hV_open.frontier_eq ▸ hfr).2 (hA_sub_V (hF₀_sub_A hx.2)))
            (hB.inter hF₀_m)
        have hFVc_0 : (complementCauchyFluxMeasure Ω ℱ' V).restrict F₀ = 0 := by
          rw [(complementCauchyFluxMeasure_eq_restrict hℱ' hVΩ hVc_ad hδ_pos hVE_δ hE_str).1]
          ext B hB
          rw [VectorMeasure.restrict_apply _ hF₀_m hB,
            VectorMeasure.restrict_apply _ (isOpen_exhaustionDomain hΩ δ).measurableSet
              (hB.inter hF₀_m), _root_.zero_apply]
          have hdisj_W : Disjoint A (frontier (E_δ \ closure V)) := by
            rw [disjoint_left]; intro y hyA hyfr
            have hnot : y ∉ closure (E_δ \ closure V) := fun hycl ↦ by
              obtain ⟨z, hzA, hzW⟩ := mem_closure_iff.mp hycl A hA_open hyA
              exact hzW.2 (hA_sub_clV hzA)
            exact hnot hyfr.1
          exact (VectorMeasure.variation_apply_eq_zero isClosed_frontier.measurableSet.compl).mp
            (isConcentratedOn_iff.mp (isConcentratedOn_cauchyFluxMeasure Ω ℱ' (E_δ \ closure V)))
            ((B ∩ F₀) ∩ E_δ)
            (fun _ hx hfr ↦ disjoint_left.mp hdisj_W (hF₀_sub_A hx.1.2) hfr)
            ((hB.inter hF₀_m).inter (isOpen_exhaustionDomain hΩ δ).measurableSet)
        have hF₀_pos_eq : F₀ = cubeOpenFace (a qp) (b qp) (j, false) := by
          rw [show F₀ = cubeOpenFace (a p₀) (b p₀) (j, side₀) from rfl,
            cubeOpenFace_eq_setOf (hab p₀ hp₀) j side₀,
            cubeOpenFace_eq_setOf (hab qp hqp) j false]
          ext y; simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, hpos_qp.2, c]
          exact and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun hij ↦ by
            rw [(hpos_qp.1 i hij).1, (hpos_qp.1 i hij).2]
        have hF₀_neg_eq : F₀ = cubeOpenFace (a qm) (b qm) (j, true) := by
          rw [show F₀ = cubeOpenFace (a p₀) (b p₀) (j, side₀) from rfl,
            cubeOpenFace_eq_setOf (hab p₀ hp₀) j side₀,
            cubeOpenFace_eq_setOf (hab qm hqm) j true]
          ext y; simp only [Set.mem_ofPred_eq, ↓reduceIte, hneg_qm.2, c]
          exact and_congr_right fun _ ↦ forall_congr' fun i ↦ imp_congr_right fun hij ↦ by
            rw [(hneg_qm.1 i hij).1, (hneg_qm.1 i hij).2]
        have hrest_pos : (cauchyFluxMeasure Ω ℱ' (Qp qp)).restrict F₀ =
            (extendedCauchyFluxMeasure Ω ℱ' (coordHalfSpacePos j c)).restrict F₀ := by
          rw [hF₀_pos_eq, restrict_cubeOpenFace_openCube_eq hℱ' (hab qp hqp) (href_cc qp hqp)
            (href_goodK qp hqp) (href_skel qp hqp) j false]; simp [hpos_qp.2]
        have hrest_neg : (cauchyFluxMeasure Ω ℱ' (Qp qm)).restrict F₀ =
            -(extendedCauchyFluxMeasure Ω ℱ' (coordHalfSpacePos j c)).restrict F₀ := by
          rw [hF₀_neg_eq, restrict_cubeOpenFace_openCube_eq hℱ' (hab qm hqm) (href_cc qm hqm)
            (href_goodK qm hqm) (href_skel qm hqm) j true]; simp [hneg_qm.2]
        have hpair_sub : ({qp, qm} : Finset ((Fin n → ℚ) × (Fin n → ℚ))) ⊆ refined := by
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact hqp
          · exact Finset.mem_singleton.mp hq' ▸ hqm
        have hzero_rest (q : (Fin n → ℚ) × (Fin n → ℚ)) (hq : q ∈ refined)
            (hnot : q ∉ ({qp, qm} : Finset ((Fin n → ℚ) × (Fin n → ℚ)))) :
            (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ = 0 ∧
              (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ = 0 := by
          have h1 : q ≠ qp := by rintro rfl; exact hnot (by simp)
          have h2 : q ≠ qm := by rintro rfl; exact hnot (by simp)
          exact hzero_nonadj hq (fun hp ↦ h1 (hpos_uniq hq hqp hp hpos_qp))
            (fun hn ↦ h2 (hneg_uniq hq hqm hn hneg_qm))
        have hsum_in : ∑ q ∈ refined, (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ = 0 := by
          rw [← Finset.sum_subset hpair_sub (fun q hq hnot ↦ (hzero_rest q hq hnot).1),
            Finset.sum_pair hqp_ne_qm, hrest_pos, hrest_neg, add_neg_cancel]
        have hcomp_neg (q : (Fin n → ℚ) × (Fin n → ℚ)) (hq : q ∈ refined) :
            (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ =
              -(cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ := by
          have hneg := cauchyFluxMeasure_openCube_eq_neg_complement hℱ' (hab q hq) (href_cc q hq)
            (href_goodK q hq) (href_skel q hq)
          ext B hB; rw [VectorMeasure.restrict_apply _ hF₀_m hB, _root_.neg_apply,
            VectorMeasure.restrict_apply _ hF₀_m hB, hneg, _root_.neg_apply, neg_neg]
        have hsum_out : ∑ q ∈ refined, (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F₀ =
            0 := by
          rw [← Finset.sum_subset hpair_sub (fun q hq hnot ↦ (hzero_rest q hq hnot).2),
            Finset.sum_pair hqp_ne_qm, hcomp_neg qp hqp, hcomp_neg qm hqm, hrest_pos, hrest_neg,
            neg_neg, neg_add_cancel]
        rw [hFV_0, hFVc_0, hsum_in, hsum_out]; exact ⟨rfl, rfl⟩
      · exact hsingle_adj hqp fun q hq hne ↦
          ⟨fun hp ↦ hne (hpos_uniq hq hqp hp hpos_qp), fun hn ↦ h_neg ⟨q, hq, hn⟩⟩
    · obtain ⟨qm, hqm, hneg_qm⟩ := hex_one.resolve_left h_pos
      exact hsingle_adj hqm fun q hq hne ↦
        ⟨fun hp ↦ h_pos ⟨q, hq, hp⟩, fun hn ↦ hne (hneg_uniq hq hqm hn hneg_qm)⟩
  let U_fr := ⋃ p ∈ refined, frontier (Qp p)
  have hU_fr_m : MeasurableSet U_fr :=
    refined.measurableSet_biUnion fun _ _ ↦ isClosed_frontier.measurableSet
  let faces : Finset (Set (Euc (Fin n))) :=
    (refined ×ˢ (Finset.univ : Finset (Fin n × Bool))).image
      (fun ps ↦ cubeOpenFace (a ps.1) (b ps.1) ps.2)
  have hfaces_m : ∀ F ∈ faces, MeasurableSet F := by
    intro F hF
    obtain ⟨ps, _, rfl⟩ := Finset.mem_image.mp hF
    exact measurableSet_cubeOpenFace _ _ _
  have hfaces_disj : (faces : Set (Set (Euc (Fin n)))).PairwiseDisjoint id := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨⟨p₁, s₁⟩, hp₁s₁, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨⟨p₂, s₂⟩, hp₂s₂, rfl⟩ := Finset.mem_image.mp hF₂
    have hp₁ := (Finset.mem_product.mp hp₁s₁).1
    have hp₂ := (Finset.mem_product.mp hp₂s₂).1
    exact (grid_cubeOpenFace_eq_or_disjoint (hab p₁ hp₁) (hab p₂ hp₂)
      (href_grid p₁ hp₁) (href_grid p₂ hp₂) s₁ s₂).resolve_left hne
  have hU_sdiff_eq : U_fr \ S₂ = ⋃ F ∈ faces, F := by
    ext x; simp only [U_fr, S₂, faces, Set.mem_sdiff, mem_iUnion₂, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨p, hp, hxp⟩, hxnS₂⟩
      have hxnsk : x ∉ cubeTwoSkeleton (a p) (b p) := fun hsk ↦ hxnS₂ ⟨p, hp, hsk⟩
      have hx_diff : x ∈ ⋃ s ∈ (Finset.univ : Finset (Fin n × Bool)),
          cubeOpenFace (a p) (b p) s := by
        rw [biUnion_cubeOpenFace_eq (hab p hp)]; exact ⟨hxp, hxnsk⟩
      obtain ⟨s, _, hxs⟩ := mem_iUnion₂.mp hx_diff
      exact ⟨cubeOpenFace (a p) (b p) s, ⟨(p, s), hp, rfl⟩, hxs⟩
    · rintro ⟨_, ⟨⟨p, s⟩, hp, rfl⟩, hxs⟩
      have hxp : x ∈ frontier (Qp p) := by rw [cubeOpenFace_def] at hxs; exact hxs.1.1
      refine ⟨⟨p, hp, hxp⟩, ?_⟩
      rintro ⟨q, hq, hxq⟩
      exact disjoint_left.mp (openFace_disjoint_grid_twoSkeleton (hab p hp)
        (fun i ↦ (href_grid p hp i).2.2) (fun i ↦ (href_grid q hq i).1)
        (fun i ↦ (href_grid q hq i).2.1) s) hxs hxq
  have hfaces_rest (F : Set (Euc (Fin n))) (hF : F ∈ faces) :
      (cauchyFluxMeasure Ω ℱ' V).restrict F =
        ∑ q ∈ refined, (cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F ∧
      (complementCauchyFluxMeasure Ω ℱ' V).restrict F =
        ∑ q ∈ refined, (complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F := by
    obtain ⟨⟨p₀, s₀⟩, hps, rfl⟩ := Finset.mem_image.mp hF
    exact hface_restrict p₀ (Finset.mem_product.mp hps).1 s₀
  have hdecomp_eval (τ : SignM n) (hconc : IsConcentratedOn τ U_fr) (hvar0 : τ.variation S₂ = 0)
      {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
      τ B = ∑ F ∈ faces, (τ.restrict F) B := by
    have h0_compl : τ (B \ U_fr) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hU_fr_m.compl).mp (isConcentratedOn_iff.mp hconc)
        (B \ U_fr) (fun _ hx ↦ hx.2) (hB.diff hU_fr_m)
    have h1 : τ B = τ (B ∩ U_fr) := by
      conv_lhs => rw [← Set.inter_union_sdiff B U_fr]
      rw [τ.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
        (hB.inter hU_fr_m) (hB.diff hU_fr_m), h0_compl, add_zero]
    have hpart : B ∩ U_fr = (B ∩ (U_fr \ S₂)) ∪ (B ∩ (U_fr ∩ S₂)) := by
      ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have h0_S₂ : τ (B ∩ (U_fr ∩ S₂)) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hS₂_m).mp hvar0 _
        (inter_subset_right.trans inter_subset_right) (hB.inter (hU_fr_m.inter hS₂_m))
    have h2 : τ B = τ (B ∩ (U_fr \ S₂)) := by
      have hdisj_part : Disjoint (B ∩ (U_fr \ S₂)) (B ∩ (U_fr ∩ S₂)) :=
        Disjoint.mono inter_subset_right (inter_subset_right.trans inter_subset_right)
          disjoint_sdiff_self_left
      rw [h1, hpart, τ.of_union hdisj_part
        (hB.inter (hU_fr_m.diff hS₂_m)) (hB.inter (hU_fr_m.inter hS₂_m)), h0_S₂, add_zero]
    have hBU_eq : B ∩ (U_fr \ S₂) = ⋃ F ∈ faces, (B ∩ F) := by
      rw [hU_sdiff_eq, inter_iUnion₂]
    have hBU_disj : (faces : Set (Set (Euc (Fin n)))).PairwiseDisjoint (fun F ↦ B ∩ F) :=
      fun F₁ hF₁ F₂ hF₂ hne ↦
        (hfaces_disj hF₁ hF₂ hne).mono inter_subset_right inter_subset_right
    rw [h2, hBU_eq, τ.of_biUnion_finset hBU_disj fun F hF ↦ hB.inter (hfaces_m F hF)]
    exact Finset.sum_congr rfl fun F hF ↦ (VectorMeasure.restrict_apply τ (hfaces_m F hF) hB).symm
  constructor
  · ext B hB
    rw [hdecomp_eval _ ((isConcentratedOn_cauchyFluxMeasure Ω ℱ' V).mono hfrV_sub) hFV_S₂ hB,
      signedMeasure_finset_sum_apply_local]
    calc ∑ F ∈ faces, ((cauchyFluxMeasure Ω ℱ' V).restrict F) B
        = ∑ F ∈ faces, ∑ q ∈ refined, ((cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F) B :=
          Finset.sum_congr rfl fun F hF ↦ by
            rw [(hfaces_rest F hF).1, signedMeasure_finset_sum_apply_local]
      _ = ∑ q ∈ refined, ∑ F ∈ faces, ((cauchyFluxMeasure Ω ℱ' (Qp q)).restrict F) B :=
          Finset.sum_comm
      _ = ∑ q ∈ refined, cauchyFluxMeasure Ω ℱ' (Qp q) B :=
          Finset.sum_congr rfl fun q hq ↦ (hdecomp_eval _
            ((isConcentratedOn_cauchyFluxMeasure Ω ℱ' (Qp q)).mono
              (subset_biUnion_of_mem (u := fun p ↦ frontier (Qp p)) hq))
            (hFQ_S₂ q hq).1 hB).symm
  · ext B hB
    rw [hdecomp_eval _ ((isConcentratedOn_complementCauchyFluxMeasure Ω ℱ' V).mono hfrV_sub)
      hFVc_S₂ hB, signedMeasure_finset_sum_apply_local]
    calc ∑ F ∈ faces, ((complementCauchyFluxMeasure Ω ℱ' V).restrict F) B
        = ∑ F ∈ faces, ∑ q ∈ refined, ((complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F) B :=
          Finset.sum_congr rfl fun F hF ↦ by
            rw [(hfaces_rest F hF).2, signedMeasure_finset_sum_apply_local]
      _ = ∑ q ∈ refined, ∑ F ∈ faces, ((complementCauchyFluxMeasure Ω ℱ' (Qp q)).restrict F) B :=
          Finset.sum_comm
      _ = ∑ q ∈ refined, complementCauchyFluxMeasure Ω ℱ' (Qp q) B :=
          Finset.sum_congr rfl fun q hq ↦ (hdecomp_eval _
            ((isConcentratedOn_complementCauchyFluxMeasure Ω ℱ' (Qp q)).mono
              (subset_biUnion_of_mem (u := fun p ↦ frontier (Qp p)) hq))
            (hFQ_S₂ q hq).2 hB).symm

/-- **Equation (9.22) (`\label{eq:V_flux_add}`, Lemma 9.4, `main.tex` lines 4096–4102)**:
for any pairwise disjoint family $\{Q_r\}_{r=1}^k \subseteq \mathcal{Q}_\Omega(x_0)$ and
$V = \mathrm{int}\left(\bigcup_{r=1}^k \overline{Q_r}\right)$,
$\mathcal{F}_V = \sum_{r=1}^k \mathcal{F}_{Q_r}$ and
$\mathcal{F}_{\overline{V}^{\mathrm{c}}} =
\sum_{r=1}^k \mathcal{F}_{\overline{Q_r}^{\mathrm{c}}}$. -/
theorem goodCubeUnion_flux_eq_sum_disjoint {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {x₀ : Euc (Fin n)} (hx₀ : IsGoodCubeShift Ω σ μ ℱ x₀)
    {k : ℕ} {Q : Fin k → Set (Euc (Fin n))} (hQ : ∀ r : Fin k, Q r ∈ goodCubeCollection Ω x₀)
    (hQ_disj : Pairwise (Disjoint on Q)) :
    let V := interior (⋃ r : Fin k, closure (Q r))
    cauchyFluxMeasure Ω ℱ V = ∑ r : Fin k, cauchyFluxMeasure Ω ℱ (Q r) ∧
      complementCauchyFluxMeasure Ω ℱ V = ∑ r : Fin k, complementCauchyFluxMeasure Ω ℱ (Q r) := by
  classical
  obtain ⟨G, refined, -, href, href_disj, hcov⟩ := exists_elementary_goodCube_refinement x₀ hQ
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  let Qp := fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦ openCube (a p) (b p)
  obtain ⟨hx₀_1, hx₀_2⟩ := isGoodCubeShift_iff.mp hx₀
  have hgoodK (p : (Fin n → ℚ) × (Fin n → ℚ)) (_hp : p ∈ refined) (i : Fin n) :
      a p i ∉ badHyperplaneSetK Ω σ μ i ∧ b p i ∉ badHyperplaneSetK Ω σ μ i :=
    ⟨(hx₀_1 (p.1 i) i).1, (hx₀_1 (p.2 i) i).1⟩
  have hskel (p : (Fin n → ℚ) × (Fin n → ℚ)) (_hp : p ∈ refined) :
      HasNullCubeTwoSkeleton Ω μ (a p) (b p) := (hx₀_2 p.1 p.2).1
  have hV_elem := goodCubeUnion_flux_eq_sum_elementary hℱ refined x₀
    (fun p hp ↦ (href p hp).1) (fun p hp ↦ (href p hp).2.1) (fun p hp ↦ (href p hp).2.2.1)
    hgoodK hskel href_disj
  dsimp only at hV_elem
  rw [hcov] at hV_elem
  let refOf : Fin k → Finset ((Fin n → ℚ) × (Fin n → ℚ)) := fun r ↦
    refined.filter fun p ↦ Qp p ⊆ Q r
  have hp_nonempty {p : (Fin n → ℚ) × (Fin n → ℚ)} (hp : p ∈ refined) : (Qp p).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun i ↦ (a p i + b p i) / 2), mem_openCube.mpr fun i ↦ ?_⟩
    have hlt : a p i < b p i := by
      dsimp [a, b]; linarith [show (p.1 i : ℝ) < p.2 i by exact_mod_cast (href p hp).1 i]
    simp only [mem_Ioo]; exact ⟨by linarith, by linarith⟩
  have href_disj_r : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint refOf := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨hp, hsub₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨-, hsub₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨z, hz⟩ := hp_nonempty hp
    exact disjoint_left.mp (hQ_disj hne) (hsub₁ hz) (hsub₂ hz)
  have href_union : Finset.univ.biUnion refOf = refined := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, refOf, Finset.mem_filter]
    exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ by
      obtain ⟨r, hsub⟩ := (href p hp).2.2.2.2; exact ⟨r, hp, hsub⟩⟩
  have hQr_open (r : Fin k) : IsOpen (Q r) := by
    obtain ⟨_, _, _, _, hQr⟩ := mem_goodCubeCollection.mp (hQ r)
    rw [hQr]; exact isOpen_openCube _ _
  have hQr_int_cl (r : Fin k) : interior (closure (Q r)) = Q r := by
    obtain ⟨q₁, q₂, hq, -, hQr⟩ := mem_goodCubeCollection.mp (hQ r)
    have hab_r : ∀ i : Fin n, x₀.ofLp i + (q₁ i : ℝ) < x₀.ofLp i + (q₂ i : ℝ) := fun i ↦ by
      linarith [show (q₁ i : ℝ) < q₂ i by exact_mod_cast hq i]
    rw [hQr, closure_openCube hab_r, interior_closedCube]
  have hQr_cov (r : Fin k) : (⋃ p ∈ refOf r, closure (Qp p)) = closure (Q r) := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ closure_mono (Finset.mem_filter.mp hp).2) ?_
    have hclosed : IsClosed (⋃ p ∈ refOf r, closure (Qp p)) :=
      isClosed_biUnion_finset fun _ _ ↦ isClosed_closure
    refine closure_minimal (fun y hy ↦ ?_) hclosed
    have hy_all : y ∈ ⋃ p ∈ refined, closure (Qp p) :=
      hcov.symm ▸ subset_iUnion (fun s ↦ closure (Q s)) r (subset_closure hy)
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy_all
    obtain ⟨s, hsub_s⟩ := (href p hp).2.2.2.2
    have hsr : s = r := by
      by_contra hne
      have hdisj_cl : Disjoint (Q r) (closure (Q s)) :=
        (hQ_disj (Ne.symm hne)).closure_right (hQr_open r)
      exact disjoint_left.mp hdisj_cl hy (closure_mono hsub_s hyp)
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hp, hsr ▸ hsub_s⟩) hyp
  have hQr_elem (r : Fin k) :
      cauchyFluxMeasure Ω ℱ (Q r) = ∑ p ∈ refOf r, cauchyFluxMeasure Ω ℱ (Qp p) ∧
        complementCauchyFluxMeasure Ω ℱ (Q r) =
          ∑ p ∈ refOf r, complementCauchyFluxMeasure Ω ℱ (Qp p) := by
    have hs : refOf r ⊆ refined := Finset.filter_subset _ _
    have helem := goodCubeUnion_flux_eq_sum_elementary hℱ (refOf r) x₀
      (fun p hp ↦ (href p (hs hp)).1) (fun p hp ↦ (href p (hs hp)).2.1)
      (fun p hp ↦ (href p (hs hp)).2.2.1) (fun p hp ↦ hgoodK p (hs hp))
      (fun p hp ↦ hskel p (hs hp)) (href_disj.subset hs)
    dsimp only at helem; rwa [hQr_cov r, hQr_int_cl r] at helem
  dsimp only
  rw [hV_elem.1, hV_elem.2, ← href_union, Finset.sum_biUnion href_disj_r,
    Finset.sum_biUnion href_disj_r]
  exact ⟨Finset.sum_congr rfl fun r _ ↦ (hQr_elem r).1.symm,
    Finset.sum_congr rfl fun r _ ↦ (hQr_elem r).2.symm⟩

/-- **Lemma 9.4 (`\label{lem:good_cube_union}`, `\label{eq:two_sided_recovery}`, `main.tex`
lines 3943–4106)**: for every $V \in \mathcal{V}_\Omega = \mathrm{goodCubeUnionCollection}\,
(\mathrm{goodCubeCollection}\,\Omega\,x_0)$, $V \in \widetilde{\mathcal{O}}_\mu$,
$(\overline{V})^{\mathrm{c}} \in \widetilde{\mathcal{O}}_\mu$, $\mu(\partial V) = 0$, and
$\mathcal{F}_V = (\mathbf{F} \cdot \nu)_{\partial V} = -\mathcal{F}_{\overline{V}^{\mathrm{c}}} =
-(\mathbf{F} \cdot \nu)_{\partial \overline{V}^{\mathrm{c}}}$ as signed Borel measures and on
Borel $S \subseteq \partial V$. -/
theorem goodCubeUnion_recovery {Ω V : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {x₀ : Euc (Fin n)} (hx₀ : IsGoodCubeShift Ω σ μ ℱ x₀)
    (hV : V ∈ goodCubeUnionCollection (goodCubeCollection Ω x₀)) :
    let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
    let F := constructedFluxField Ω σ μ ℱ
    V ∈ strongAdaptedOpenClass Ω μ ∧ (closure V)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
    IsCompactlyContained V Ω ∧ μ (frontier V) = 0 ∧
    (∃! ν : SignM n, HasNormalTraceMeasure Ω F V ν) ∧
    ∀ ν : SignM n, HasNormalTraceMeasure Ω F V ν →
      cauchyFluxMeasure Ω ℱ V = ν ∧ ν = -complementCauchyFluxMeasure Ω ℱ V ∧
      -complementCauchyFluxMeasure Ω ℱ V = -exteriorNormalTraceMeasure Ω₀ F V ∧
      ∀ S, MeasurableSet S → S ⊆ frontier V →
        ℱ V S = ν S ∧ ν S = -complementCauchyFluxMeasure Ω ℱ V S ∧
        -complementCauchyFluxMeasure Ω ℱ V S = -exteriorNormalTraceMeasure Ω₀ F V S := by
  let _ := hℱ.isFiniteMeasure_mu
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  let F := constructedFluxField Ω σ μ ℱ; let ℱ_F := normalTraceCauchyFlux Ω₀ F
  have hℱ_F := isCauchyFlux_normalTrace_constructedFluxField hℱ
  obtain ⟨_, hVΩ, hfrV_null, hV_str, hVc_str⟩ :=
    goodCubeUnion_strongAdapted_and_frontier_null hℱ hx₀ hV
  have hV_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hV_str
  have hV_ad' : V ∈ adaptedOpenClass Ω (domScale n • μ) := by
    rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  have hex_ν := existsUnique_hasNormalTraceMeasure_constructedFluxField hℱ hV_ad
  obtain ⟨k, Q, hQ, hV_eq⟩ := hV
  obtain ⟨G, refined, -, href, href_disj, hcov⟩ := exists_elementary_goodCube_refinement x₀ hQ
  let a : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.1 i : ℝ)
  let b : ((Fin n → ℚ) × (Fin n → ℚ)) → Fin n → ℝ := fun p i ↦ x₀.ofLp i + (p.2 i : ℝ)
  let Qp := fun p : (Fin n → ℚ) × (Fin n → ℚ) ↦ openCube (a p) (b p)
  have hV_ref : V = interior (⋃ p ∈ refined, closure (Qp p)) := by rw [hV_eq, ← hcov]
  obtain ⟨hx₀_1, hx₀_2⟩ := isGoodCubeShift_iff.mp hx₀
  have helem_ℱ := goodCubeUnion_flux_eq_sum_elementary hℱ refined x₀
    (fun p hp ↦ (href p hp).1) (fun p hp ↦ (href p hp).2.1) (fun p hp ↦ (href p hp).2.2.1)
    (fun p _ i ↦ ⟨(hx₀_1 (p.1 i) i).1, (hx₀_1 (p.2 i) i).1⟩)
    (fun p _ ↦ (hx₀_2 p.1 p.2).1) href_disj
  have helem_F := goodCubeUnion_flux_eq_sum_elementary hℱ_F refined x₀
    (fun p hp ↦ (href p hp).1) (fun p hp ↦ (href p hp).2.1) (fun p hp ↦ (href p hp).2.2.1)
    (fun p _ i ↦ ⟨(hx₀_1 (p.1 i) i).2.1, (hx₀_1 (p.2 i) i).2.1⟩) (fun p _ ↦ (hx₀_2 p.1 p.2).2)
    href_disj
  dsimp only at helem_ℱ helem_F; rw [← hV_ref] at helem_ℱ helem_F
  have hp_eq (p : (Fin n → ℚ) × (Fin n → ℚ)) (hp : p ∈ refined) :
      cauchyFluxMeasure Ω ℱ (Qp p) = cauchyFluxMeasure Ω ℱ_F (Qp p) ∧
      cauchyFluxMeasure Ω ℱ_F (Qp p) = -complementCauchyFluxMeasure Ω ℱ (Qp p) ∧
      complementCauchyFluxMeasure Ω ℱ (Qp p) = complementCauchyFluxMeasure Ω ℱ_F (Qp p) := by
    have hprops := isGoodCubeShift_cube_props hℱ hx₀ (href p hp).1 (href p hp).2.2.1
    obtain ⟨νp, hνp, -⟩ := hprops.2.2.2.2.2.2.2.2.1
    obtain ⟨hc1, hc2, hc3, -⟩ := hprops.2.2.2.2.2.2.2.2.2 νp hνp
    have hQp_ad' : Qp p ∈ adaptedOpenClass Ω (domScale n • μ) := by
      rw [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
      exact strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hprops.1
    have hℱF_νp : cauchyFluxMeasure Ω ℱ_F (Qp p) = νp := cauchyFluxMeasure_normalTraceCauchyFlux Ω₀
      (isExtendedDivMeasure_constructedFluxField hℱ)
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ) hQp_ad' hνp
    exact ⟨hc1.trans hℱF_νp.symm, hℱF_νp.trans hc2,
      (neg_inj.mp hc3).trans (exteriorNormalTraceMeasure_def Ω₀ F (Qp p))⟩
  refine ⟨hV_str, hVc_str, hVΩ, hfrV_null, hex_ν, fun ν hν ↦ ?_⟩
  have hℱF_ν : cauchyFluxMeasure Ω ℱ_F V = ν := cauchyFluxMeasure_normalTraceCauchyFlux Ω₀
    (isExtendedDivMeasure_constructedFluxField hℱ)
    (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
    (variation_constructedFluxField_le_domScale hℱ) hV_ad' hν
  have h1 : cauchyFluxMeasure Ω ℱ V = ν := by
    rw [← hℱF_ν, helem_ℱ.1, helem_F.1]; exact Finset.sum_congr rfl fun p hp ↦ (hp_eq p hp).1
  have h2 : ν = -complementCauchyFluxMeasure Ω ℱ V := by
    rw [← hℱF_ν, helem_F.1, helem_ℱ.2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ (hp_eq p hp).2.1
  have h3 : -complementCauchyFluxMeasure Ω ℱ V = -exteriorNormalTraceMeasure Ω₀ F V := by
    rw [exteriorNormalTraceMeasure_def]
    change -complementCauchyFluxMeasure Ω ℱ V = -complementCauchyFluxMeasure Ω ℱ_F V
    rw [helem_ℱ.2, helem_F.2]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun p hp ↦ (hp_eq p hp).2.2)
  refine ⟨h1, h2, h3, fun S hS hSV ↦ ?_⟩
  rw [← cauchyFluxMeasure_apply hℱ hV_ad hS hSV]
  exact ⟨congrArg (· S) h1, congrArg (· S) h2, congrArg (· S) h3⟩
end GoodCubeUnion
end Papers.arxiv_2410_09214
