module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13821.StarGraphRetract

/-!
# Continuous `S_n`-Equivariant Retraction `F_n(Γ_k) → |K_n(Γ_k)|`

This module constructs the explicit continuous $S_n$-equivariant retraction
`starConfigRetract` from $F_n(\Gamma_k)$ onto Lütgehetmann's $1$-dimensional cube complex
$|K_n(\Gamma_k)|$ and proves its exact left-inverse identity `starConfigRetract_embed`:
`starConfigRetract k n (starConfigEmbed k n y) = y` for every `y ∈ |K_n(Γ_k)|`.

The strong deformation homotopy `starConfigDeformHomotopy`, homotopy equivalence
`F_n(Γ_k) ≃ₕ |K_n(Γ_k)|`, higher singular homology vanishing, and Ghrist's fundamental group
and first Betti number theorems are proved in `Papers.arxiv_2401_13821.StarGraphHomotopy`.

## Main declarations

- `StarGraphConfig.existsUnique_popVertex`, `StarGraphConfig.retractWeightGeTwo`,
  `StarGraphConfig.retractWeightGeTwo_edge`, `StarGraphConfig.starConfigRetract_val_ge_two`:
  barycentric coordinate construction for `n ≥ 2`.
- `StarGraphConfig.starConfigRetract`, `StarGraphConfig.starConfigRetract_smul`,
  `StarGraphConfig.starConfigRetract_embed`: continuous $S_n$-equivariant retraction onto
  $|K_n(\Gamma_k)|$ with exact left-inverse property `r ∘ ι = id`.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{cube complex for configuration space}` (retraction):
  `StarGraphConfig.starConfigRetract`, `StarGraphConfig.starConfigRetract_smul`,
  `StarGraphConfig.starConfigRetract_embed`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex Set Topology
open PaperLib.Topology
open scoped ContinuousMap unitInterval

namespace StarGraphConfig

section Retraction

/-- When `0 < retractParam hn x < 1`, the unique minimum-radius particle `p` sits at the head of
its ray list in `configVertex x`. -/
lemma existsUnique_popVertex {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)}
    (hs0 : 0 < retractParam hn x) (hs1 : retractParam hn x < 1) :
    ∃ (p : Fin n) (j : Fin k) (rest : List (Fin n)),
      (configVertex x).center = none ∧ (configVertex x).rays j = p :: rest ∧
      starRadius (x p) = minRadius (by omega) x := by
  have hlt := minRadius_lt_secondMinRadius_of_retractParam_lt_one hn hs1
  obtain ⟨p, hp⟩ := exists_minRadius (by omega) x
  have hnc : ∀ q : Fin n, x q ≠ starCenter k := fun q hq ↦
    hs0.ne' ((retractParam_eq_zero_iff hn x).mpr ⟨q, hq⟩)
  have hv : (configVertex x).center = none := (configVertex_center_none_iff x).mpr hnc
  obtain ⟨j, hjpos, _⟩ := existsUnique_ray_of_ne_center (hnc p)
  have hpmem : p ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j p).mpr hjpos
  cases hlist : (configVertex x).rays j with
  | nil => rw [hlist] at hpmem; simp at hpmem
  | cons a rest =>
    have hap : a = p := by
      by_contra hne
      have hpw := pairwise_lt_configRayList x j
      rw [← configVertex_rays, hlist, List.pairwise_cons] at hpw
      have hp_rest : p ∈ rest :=
        (List.mem_cons.mp (hlist ▸ hpmem)).resolve_left (fun h ↦ hne h.symm)
      have h1 : starRadius (x a) < starRadius (x p) := hpw.1 p hp_rest
      have h2 := secondMinRadius_le_of_ne hn (hp.symm ▸ hlt) hne
      linarith
    subst hap
    exact ⟨a, j, rest, hv, hlist, hp⟩

/-- Barycentric coordinate of `starConfigRetract k n x` at vertex `w : StarConfigVertex k n`
for `n ≥ 2`. -/
def retractWeightGeTwo {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (w : StarConfigVertex k n) : ℝ :=
  if hs1 : retractParam hn x = 1 then
    if w = configVertex x then 1 else 0
  else if hs0 : retractParam hn x = 0 then
    if w = configVertex x then 1 else 0
  else
    let hex := existsUnique_popVertex hn
      (lt_of_le_of_ne (retractParam_nonneg hn x) (Ne.symm hs0))
      (lt_of_le_of_ne (retractParam_le_one hn x) hs1)
    let p := Classical.choose hex
    let j := Classical.choose (Classical.choose_spec hex)
    let rest := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    let u := (configVertex x).popRay hspec.1 j p rest hspec.2.1
    if w = u then 1 - retractParam hn x
    else if w = configVertex x then retractParam hn x
    else 0

/-- Simplification of `retractWeightGeTwo` when `retractParam hn x = 1`. -/
lemma retractWeightGeTwo_of_eq_one {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} (hs1 : retractParam hn x = 1)
    (w : StarConfigVertex k n) :
    retractWeightGeTwo hn x w = if w = configVertex x then 1 else 0 := by
  unfold retractWeightGeTwo; simp [hs1]

/-- Simplification of `retractWeightGeTwo` when `retractParam hn x = 0`. -/
lemma retractWeightGeTwo_of_eq_zero {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} (hs0 : retractParam hn x = 0)
    (w : StarConfigVertex k n) :
    retractWeightGeTwo hn x w = if w = configVertex x then 1 else 0 := by
  unfold retractWeightGeTwo; simp [hs0]

/-- Edge characterization of `retractWeightGeTwo` when `0 < s(x) < 1`. -/
lemma retractWeightGeTwo_edge {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)}
    (hs0 : 0 < retractParam hn x) (hs1 : retractParam hn x < 1)
    {p : Fin n} (hp : starRadius (x p) = minRadius (by omega) x)
    {j : Fin k} {rest : List (Fin n)}
    (hv : (configVertex x).center = none) (hj : (configVertex x).rays j = p :: rest)
    (w : StarConfigVertex k n) :
    retractWeightGeTwo hn x w =
      if w = (configVertex x).popRay hv j p rest hj then 1 - retractParam hn x
      else if w = configVertex x then retractParam hn x else 0 := by
  have hne1 : retractParam hn x ≠ 1 := hs1.ne
  have hne0 : retractParam hn x ≠ 0 := hs0.ne'
  unfold retractWeightGeTwo
  simp only [hne1, hne0, ↓reduceDIte]
  have hpop_eq : ∀ (h0' : 0 < retractParam hn x) (h1' : retractParam hn x < 1),
      let hex := existsUnique_popVertex hn h0' h1'
      let p' := Classical.choose hex
      let j' := Classical.choose (Classical.choose_spec hex)
      let rest' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      (configVertex x).popRay hspec.1 j' p' rest' hspec.2.1 =
        (configVertex x).popRay hv j p rest hj := by
    intro h0' h1'
    dsimp only
    set hex := existsUnique_popVertex hn h0' h1'
    set p' := Classical.choose hex
    set j' := Classical.choose (Classical.choose_spec hex)
    set rest' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have hspec : (configVertex x).center = none ∧ (configVertex x).rays j' = p' :: rest' ∧
        starRadius (x p') = minRadius (by omega) x :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have hpp' : p' = p := by
      by_contra hne
      have hlt2 := minRadius_lt_secondMinRadius_of_retractParam_lt_one hn hs1
      have hge := secondMinRadius_le_of_ne hn (hp.symm ▸ hlt2) hne
      linarith [hspec.2.2]
    have hjj' : j' = j := by
      have hm1 : p ∈ (configVertex x).rays j := by rw [hj]; simp
      have hm2 : p ∈ (configVertex x).rays j' := by rw [hspec.2.1, hpp']; simp
      by_contra hne; exact (configVertex x).disjoint_rays hne hm2 hm1
    refine StarConfigVertex.ext ?_ (funext fun l ↦ ?_)
    · rw [StarConfigVertex.popRay_center, StarConfigVertex.popRay_center]
      exact congrArg some hpp'
    · rw [StarConfigVertex.popRay_rays, StarConfigVertex.popRay_rays]
      have hrest : rest' = rest := by
        have h1' : (configVertex x).rays j = p :: rest' := by rw [← hjj', hspec.2.1, hpp']
        exact (List.cons.inj (h1'.symm.trans hj)).2
      change (if l = j' then rest' else (configVertex x).rays l) = _
      rw [hjj', hrest]
  rw [hpop_eq]
  · exact hs0
  · exact hs1

private lemma retractWeightGeTwo_valid {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (∀ w, 0 ≤ retractWeightGeTwo hn x w) ∧
    (∑ w : StarConfigVertex k n, retractWeightGeTwo hn x w = 1) ∧
    (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn x)).support ∈
      (starConfigGraph k n).toSimplicialComplex := by
  by_cases hs1 : retractParam hn x = 1
  · have hfn := retractWeightGeTwo_of_eq_one hn hs1
    refine ⟨fun w ↦ by rw [hfn]; split_ifs <;> norm_num, by simp [hfn], ?_⟩
    have hsupp : (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn x)).support =
        {configVertex x} := by ext w; simp [hfn]
    rw [hsupp]; exact (starConfigGraph k n).singleton_mem_toSimplicialComplex _
  · by_cases hs0 : retractParam hn x = 0
    · have hfn := retractWeightGeTwo_of_eq_zero hn hs0
      refine ⟨fun w ↦ by rw [hfn]; split_ifs <;> norm_num, by simp [hfn], ?_⟩
      have hsupp : (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn x)).support =
          {configVertex x} := by ext w; simp [hfn]
      rw [hsupp]; exact (starConfigGraph k n).singleton_mem_toSimplicialComplex _
    · have hpos : 0 < retractParam hn x := lt_of_le_of_ne (retractParam_nonneg hn x) (Ne.symm hs0)
      have hlt : retractParam hn x < 1 := lt_of_le_of_ne (retractParam_le_one hn x) hs1
      obtain ⟨p, j, rest, hv, hj, hp⟩ := existsUnique_popVertex hn hpos hlt
      let u := (configVertex x).popRay hv j p rest hj
      let v := configVertex x
      have huv : u ≠ v := fun h ↦ by
        have hc := congrArg StarConfigVertex.center h; simp [u, v, hv] at hc
      have hfn := retractWeightGeTwo_edge hn hpos hlt hp hv hj
      refine ⟨fun w ↦ by rw [hfn]; split_ifs <;> linarith, ?_, ?_⟩
      · rw [← Finset.sum_subset (s₁ := {u, v}) (Finset.subset_univ _) fun w _ hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          rw [hfn, ite_eq_right_iff.mpr fun h ↦ (hw.1 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hw.2 h).elim]]
        rw [Finset.sum_pair huv, hfn u, hfn v]
        simp only [u, v, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (huv.symm h).elim]; ring
      · have hsupp : (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn x)).support =
            {u, v} := by
          ext w
          simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
            Finset.mem_insert, Finset.mem_singleton, hfn]
          by_cases hwu : w = u
          · subst hwu; simp [u, sub_ne_zero.mpr hlt.ne']
          · by_cases hwv : w = v
            · subst hwv; simp [u, v, hwu, hpos.ne']
            · simp [u, v, hwu, hwv]
        rw [hsupp, SimpleGraph.pair_mem_toSimplicialComplex_iff]
        exact Or.inr (Or.inl ⟨p, StarConfigVertex.popRay_center _ _ _ _ _ _, j,
          (v.pushCenter_popRay hv j p rest hj).symm⟩)

/-- Continuity of `retractWeightGeTwo hn · w` for every fixed vertex `w : StarConfigVertex k n`. -/
private lemma continuous_retractWeightGeTwo {k n : ℕ} (hn : 2 ≤ n) (w : StarConfigVertex k n) :
    Continuous (fun x ↦ retractWeightGeTwo hn x w) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hs0 : retractParam hn x₀ = 0
  · obtain ⟨p₀, hp₀⟩ := (retractParam_eq_zero_iff hn x₀).mp hs0
    let u₀ := configVertex x₀
    have hu₀c : u₀.center = some p₀ := (configVertex_center_iff x₀ p₀).mpr hp₀
    have hlt2 : starRadius (x₀ p₀) < secondMinRadius hn x₀ := by
      rw [hp₀, starRadius_starCenter]; exact secondMinRadius_pos hn x₀
    let S := Finset.univ.erase p₀
    have hS : ∀ q ∈ S, x₀ q ≠ starCenter k := fun q hq hc ↦
      (Finset.ne_of_mem_erase hq) (x₀.injective (hc.trans hp₀.symm))
    have hev1 := eventually_ray_order x₀ S
    have hev2 : ∀ᶠ x in nhds x₀, starRadius (x p₀) < secondMinRadius hn x :=
      (isOpen_lt ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval p₀))
        (continuous_secondMinRadius hn)).mem_nhds hlt2
    have hev3 : ∀ᶠ x in nhds x₀, retractParam hn x < 1 :=
      (isOpen_lt (continuous_retractParam hn) continuous_const).mem_nhds
        (show retractParam hn x₀ < 1 by rw [hs0]; norm_num)
    have hU : ∀ᶠ x in nhds x₀,
        retractWeightGeTwo hn x u₀ = 1 - retractParam hn x ∧
        (∀ w' ≠ u₀, 0 ≤ retractWeightGeTwo hn x w' ∧
          retractWeightGeTwo hn x w' ≤ retractParam hn x) := by
      filter_upwards [hev1, hev2, hev3] with x ⟨hray, hord⟩ hlt_x hs1_x
      have hother_ray : ∀ q ∈ S, ∀ j : Fin k, 0 < (x q).1 (some j) ↔ 0 < (x₀ q).1 (some j) :=
        fun q hq j ↦ by
          obtain ⟨jq, hjq, _⟩ := existsUnique_ray_of_ne_center (hS q hq)
          have hjq_x : 0 < (x q).1 (some jq) := hray q hq jq hjq
          by_cases hjj : j = jq
          · subst hjj; exact ⟨fun _ ↦ hjq, fun _ ↦ hjq_x⟩
          · rw [starGraph_coord_eq_zero_of_ne hjj hjq_x, starGraph_coord_eq_zero_of_ne hjj hjq]
      have hpw_u₀ : ∀ j : Fin k,
          (u₀.rays j).Pairwise (fun a b ↦ starRadius (x a) < starRadius (x b)) := fun j ↦ by
        have hpw0 := pairwise_lt_configRayList x₀ j
        rw [configVertex_rays]
        refine List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlti ↦ ?_
        have h1 := List.getElem_mem hi₁; have h2 := List.getElem_mem hi₂
        have h1S : (configRayList x₀ j)[i₁] ∈ S := Finset.mem_erase.mpr
          ⟨fun h ↦ by
            have := (mem_configRayList x₀ j _).mp h1
            rw [h, hp₀, starCenter_val_some] at this; exact lt_irrefl 0 this, Finset.mem_univ _⟩
        have h2S : (configRayList x₀ j)[i₂] ∈ S := Finset.mem_erase.mpr
          ⟨fun h ↦ by
            have := (mem_configRayList x₀ j _).mp h2
            rw [h, hp₀, starCenter_val_some] at this; exact lt_irrefl 0 this, Finset.mem_univ _⟩
        exact hord _ h1S _ h2S (List.pairwise_iff_getElem.mp hpw0 i₁ i₂ hi₁ hi₂ hlti)
      by_cases hs0_x : retractParam hn x = 0
      · obtain ⟨p', hp'⟩ := (retractParam_eq_zero_iff hn x).mp hs0_x
        have hp'eq : p' = p₀ := by
          by_contra hne
          have hge := secondMinRadius_le_of_ne hn hlt_x hne
          rw [hp', starRadius_starCenter] at hge; linarith [secondMinRadius_pos hn x]
        subst hp'eq
        have hveq : configVertex x = u₀ := by
          refine StarConfigVertex.ext ((configVertex_center_iff x p').mpr hp' |>.trans hu₀c.symm)
            (funext fun j ↦ ?_)
          rw [configVertex_rays]
          refine list_eq_of_pairwise_lt (r := fun q ↦ starRadius (x q))
            (pairwise_lt_configRayList x j) (hpw_u₀ j) fun q ↦ ?_
          rw [configVertex_rays, mem_configRayList, mem_configRayList]
          by_cases hqp : q = p'
          · subst hqp; simp [hp', hp₀]
          · exact hother_ray q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩) j
        have hfn : ∀ w', retractWeightGeTwo hn x w' = if w' = u₀ then 1 else 0 := fun w' ↦ by
          rw [retractWeightGeTwo_of_eq_zero hn hs0_x, hveq]
        refine ⟨by simp [hfn, hs0_x], fun w' hw' ↦ by simp [hfn, hw', hs0_x]⟩
      · have hpos_x : 0 < retractParam hn x :=
          lt_of_le_of_ne (retractParam_nonneg hn x) (Ne.symm hs0_x)
        obtain ⟨p₁, j₁, rest₁, hv₁, hj₁, hp₁⟩ := existsUnique_popVertex hn hpos_x hs1_x
        have hp₁eq : p₁ = p₀ := by
          by_contra hne
          have hge := secondMinRadius_le_of_ne hn hlt_x hne
          have hle := minRadius_le (by omega) x p₀
          linarith
        subst hp₁eq
        have hpop_eq : (configVertex x).popRay hv₁ j₁ p₁ rest₁ hj₁ = u₀ := by
          refine StarConfigVertex.ext (by simp [hu₀c]) (funext fun j ↦ ?_)
          have hmem_iff : ∀ q : Fin n,
              q ∈ ((configVertex x).popRay hv₁ j₁ p₁ rest₁ hj₁).rays j ↔ q ∈ u₀.rays j := fun q ↦ by
            rw [StarConfigVertex.popRay_rays]
            by_cases hqp : q = p₁
            · subst hqp
              have hnotu : q ∉ u₀.rays j := u₀.notMem_rays_of_center hu₀c j
              have hnotp : q ∉ (if j = j₁ then rest₁ else (configVertex x).rays j) := by
                split_ifs with hjj
                · subst hjj
                  have hnd := (configVertex x).nodup_rays j; rw [hj₁, List.nodup_cons] at hnd
                  exact hnd.1
                · intro hmem; exact (configVertex x).disjoint_rays hjj hmem (by rw [hj₁]; simp)
              simp [hnotu, hnotp]
            · have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩
              by_cases hjj : j = j₁
              · subst hjj
                have h1 : q ∈ (configVertex x).rays j ↔ q ∈ p₁ :: rest₁ := by rw [hj₁]
                rw [configVertex_rays, mem_configRayList, hother_ray q hqS j,
                  ← mem_configRayList, ← configVertex_rays] at h1
                simp only [↓reduceIte]
                simpa [hqp] using h1.symm
              · rw [ite_eq_right_iff.mpr fun h ↦ (hjj h).elim, configVertex_rays, configVertex_rays,
                  mem_configRayList, mem_configRayList, hother_ray q hqS j]
          refine list_eq_of_pairwise_lt (r := fun q ↦ starRadius (x q)) ?_ (hpw_u₀ j) hmem_iff
          rw [StarConfigVertex.popRay_rays]
          split_ifs with hjj
          · subst hjj
            have hpw := pairwise_lt_configRayList x j
            rw [← configVertex_rays, hj₁, List.pairwise_cons] at hpw
            exact hpw.2
          · rw [configVertex_rays]; exact pairwise_lt_configRayList x j
        have hfn := retractWeightGeTwo_edge hn hpos_x hs1_x hp₁ hv₁ hj₁
        refine ⟨by rw [hfn, hpop_eq]; simp, fun w' hw' ↦ ?_⟩
        rw [hfn, hpop_eq, ite_eq_right_iff.mpr fun h ↦ (hw' h).elim]
        split_ifs
        · exact ⟨hpos_x.le, le_rfl⟩
        · exact ⟨le_rfl, hpos_x.le⟩
    by_cases hwu : w = u₀
    · subst hwu
      have hcont : ContinuousAt (fun x ↦ 1 - retractParam hn x) x₀ :=
        continuousAt_const.sub (continuous_retractParam hn).continuousAt
      exact hcont.congr (hU.mono fun _ h ↦ h.1.symm)
    · have h0 : retractWeightGeTwo hn x₀ w = 0 := by
        rw [retractWeightGeTwo_of_eq_zero hn hs0]; simp [hwu, u₀]
      rw [ContinuousAt, h0]
      have htend : Filter.Tendsto (retractParam hn) (nhds x₀) (nhds 0) := by
        have h := (continuous_retractParam hn).continuousAt (x := x₀)
        rw [ContinuousAt, hs0] at h; exact h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
        (hU.mono fun _ h ↦ (h.2 w hwu).1) (hU.mono fun _ h ↦ (h.2 w hwu).2)
  · have hpos0 : 0 < retractParam hn x₀ := lt_of_le_of_ne (retractParam_nonneg hn x₀) (Ne.symm hs0)
    have hnc0 : ∀ p : Fin n, x₀ p ≠ starCenter k := fun p hp ↦
      hs0 ((retractParam_eq_zero_iff hn x₀).mpr ⟨p, hp⟩)
    let v₀ := configVertex x₀
    have hv₀c : v₀.center = none := (configVertex_center_none_iff x₀).mpr hnc0
    have hev_ray := eventually_ray_order x₀ Finset.univ
    have hev_pos : ∀ᶠ x in nhds x₀, 0 < retractParam hn x :=
      (isOpen_lt continuous_const (continuous_retractParam hn)).mem_nhds hpos0
    have hev_v : ∀ᶠ x in nhds x₀, configVertex x = v₀ := by
      filter_upwards [hev_ray, hev_pos] with x ⟨hray, hord⟩ hpos_x
      have hnc_x : ∀ p : Fin n, x p ≠ starCenter k := fun p hp ↦
        hpos_x.ne' ((retractParam_eq_zero_iff hn x).mpr ⟨p, hp⟩)
      refine StarConfigVertex.ext (by rw [(configVertex_center_none_iff x).mpr hnc_x, hv₀c])
        (funext fun j ↦ ?_)
      rw [configVertex_rays]
      have hray_iff : ∀ p : Fin n, 0 < (x p).1 (some j) ↔ 0 < (x₀ p).1 (some j) := fun p ↦ by
        obtain ⟨jp, hjp, _⟩ := existsUnique_ray_of_ne_center (hnc0 p)
        have hjp_x : 0 < (x p).1 (some jp) := hray p (Finset.mem_univ p) jp hjp
        by_cases hjj : j = jp
        · subst hjj; exact ⟨fun _ ↦ hjp, fun _ ↦ hjp_x⟩
        · rw [starGraph_coord_eq_zero_of_ne hjj hjp_x, starGraph_coord_eq_zero_of_ne hjj hjp]
      refine list_eq_of_pairwise_lt (r := fun p ↦ starRadius (x p))
        (pairwise_lt_configRayList x j) ?_ fun p ↦ by
          rw [configVertex_rays, mem_configRayList, mem_configRayList, hray_iff]
      rw [configVertex_rays]
      have hpw0 := pairwise_lt_configRayList x₀ j
      exact List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlti ↦
        hord _ (Finset.mem_univ _) _ (Finset.mem_univ _)
          (List.pairwise_iff_getElem.mp hpw0 i₁ i₂ hi₁ hi₂ hlti)
    by_cases hs1 : retractParam hn x₀ = 1
    · have hU : ∀ᶠ x in nhds x₀,
          retractWeightGeTwo hn x v₀ = retractParam hn x ∧
          (∀ w' ≠ v₀, 0 ≤ retractWeightGeTwo hn x w' ∧
            retractWeightGeTwo hn x w' ≤ 1 - retractParam hn x) := by
        filter_upwards [hev_v, hev_pos] with x hv_x hpos_x
        by_cases hs1_x : retractParam hn x = 1
        · have hfn : ∀ w', retractWeightGeTwo hn x w' = if w' = v₀ then 1 else 0 := fun w' ↦ by
            rw [retractWeightGeTwo_of_eq_one hn hs1_x, hv_x]
          exact ⟨by simp [hfn, hs1_x], fun w' hw' ↦ by simp [hfn, hw', hs1_x]⟩
        · have hlt_x : retractParam hn x < 1 :=
            lt_of_le_of_ne (retractParam_le_one hn x) hs1_x
          obtain ⟨p₁, j₁, rest₁, hv₁, hj₁, hp₁⟩ := existsUnique_popVertex hn hpos_x hlt_x
          have hfn := retractWeightGeTwo_edge hn hpos_x hlt_x hp₁ hv₁ hj₁
          set u₁ := (configVertex x).popRay hv₁ j₁ p₁ rest₁ hj₁
          have hne_uv : u₁ ≠ v₀ := fun h ↦ by
            have hc := congrArg StarConfigVertex.center h; simp [u₁, hv₀c] at hc
          refine ⟨?_, fun w' hw' ↦ ?_⟩
          · rw [hfn v₀, ite_eq_right_iff.mpr fun h ↦ (hne_uv h.symm).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hv_x.symm).elim]
          · rw [hfn w']
            by_cases hwu : w' = u₁
            · simp only [hwu, ↓reduceIte]; exact ⟨by linarith, le_rfl⟩
            · rw [ite_eq_right_iff.mpr fun h ↦ (hwu h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hw' (h.trans hv_x)).elim]
              exact ⟨le_rfl, by linarith⟩
      by_cases hwv : w = v₀
      · subst hwv
        exact (continuous_retractParam hn).continuousAt.congr (hU.mono fun _ h ↦ h.1.symm)
      · have h0 : retractWeightGeTwo hn x₀ w = 0 := by
          rw [retractWeightGeTwo_of_eq_one hn hs1]; simp [hwv, v₀]
        rw [ContinuousAt, h0]
        have htend : Filter.Tendsto (fun x ↦ 1 - retractParam hn x) (nhds x₀) (nhds 0) := by
          have hsub : ContinuousAt (fun x ↦ 1 - retractParam hn x) x₀ :=
            continuousAt_const.sub (continuous_retractParam hn).continuousAt
          rw [ContinuousAt, hs1, sub_self] at hsub; exact hsub
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
          (hU.mono fun _ h ↦ (h.2 w hwv).1) (hU.mono fun _ h ↦ (h.2 w hwv).2)
    · have hlt0 : retractParam hn x₀ < 1 := lt_of_le_of_ne (retractParam_le_one hn x₀) hs1
      obtain ⟨p₀, j₀, rest₀, hv₀, hj₀, hp₀⟩ := existsUnique_popVertex hn hpos0 hlt0
      let u₀ := v₀.popRay hv₀ j₀ p₀ rest₀ hj₀
      have hlt2 : starRadius (x₀ p₀) < secondMinRadius hn x₀ :=
        hp₀.symm ▸ minRadius_lt_secondMinRadius_of_retractParam_lt_one hn hlt0
      have hev_lt : ∀ᶠ x in nhds x₀, retractParam hn x < 1 :=
        (isOpen_lt (continuous_retractParam hn) continuous_const).mem_nhds hlt0
      have hev_min : ∀ᶠ x in nhds x₀, starRadius (x p₀) < secondMinRadius hn x :=
        (isOpen_lt ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval p₀))
          (continuous_secondMinRadius hn)).mem_nhds hlt2
      have hU : ∀ᶠ x in nhds x₀, retractWeightGeTwo hn x w =
          if w = u₀ then 1 - retractParam hn x
          else if w = v₀ then retractParam hn x else 0 := by
        filter_upwards [hev_v, hev_pos, hev_lt, hev_min] with x hv_x hpos_x hlt_x hmin_x
        have hp_min : starRadius (x p₀) = minRadius (by omega) x := by
          apply le_antisymm _ (minRadius_le _ x p₀)
          refine le_minRadius _ fun q ↦ ?_
          by_cases hqp : q = p₀
          · subst hqp; exact le_rfl
          · exact (lt_of_lt_of_le hmin_x (secondMinRadius_le_of_ne hn hmin_x hqp)).le
        have hv' : (configVertex x).center = none := hv_x.symm ▸ hv₀
        have hj' : (configVertex x).rays j₀ = p₀ :: rest₀ := hv_x.symm ▸ hj₀
        have hpop_eq : (configVertex x).popRay hv' j₀ p₀ rest₀ hj' = u₀ := by
          refine StarConfigVertex.ext rfl (funext fun j ↦ ?_)
          simp only [StarConfigVertex.popRay_rays, u₀, hv_x]
        rw [retractWeightGeTwo_edge hn hpos_x hlt_x hp_min hv' hj', hpop_eq, hv_x]
      have hcont : ContinuousAt (fun x ↦ if w = u₀ then 1 - retractParam hn x
          else if w = v₀ then retractParam hn x else 0) x₀ := by
        split_ifs
        · exact continuousAt_const.sub (continuous_retractParam hn).continuousAt
        · exact (continuous_retractParam hn).continuousAt
        · exact continuousAt_const
      exact hcont.congr (hU.mono fun _ h ↦ h.symm)

/-- The `S_n`-equivariant continuous retraction `r : F_n(Γ_k) → |K_n(Γ_k)|` for all `k, n : ℕ`. -/
def starConfigRetract (k n : ℕ) :
    C(OrderedConfigurationSpace (StarGraphSpace k) (Fin n), StarConfigComplexSpace k n) :=
  if h0 : n = 0 then
    let w0 : StarConfigVertex k n :=
      ⟨none, fun _ ↦ [],
        by simp [List.flatMap_eq_nil_iff.mpr fun (_ : Fin k) _ ↦ rfl],
        fun p ↦ (by have := p.2; omega : False).elim⟩
    ContinuousMap.const _ ((starConfigGraph k n).vertexRealization w0)
  else if h1 : n = 1 then
    let p0 : Fin n := ⟨0, by omega⟩
    let u0 : StarConfigVertex k n :=
      ⟨some p0, fun _ ↦ [],
        by simp [List.flatMap_eq_nil_iff.mpr fun (_ : Fin k) _ ↦ rfl],
        fun p ↦ by simp [Fin.ext (by omega : p.1 = p0.1)]⟩
    let zfun : OrderedConfigurationSpace (StarGraphSpace k) (Fin n) →
        StarConfigVertex k n → ℝ := fun x w ↦
      if w.center = some p0 then (x p0).1 none
      else ∑ j : Fin k, if w.rays j = [p0] then (x p0).1 (some j) else 0
    have huniq_u0 : ∀ w : StarConfigVertex k n, w.center = some p0 → w = u0 := fun w hw ↦ by
      refine StarConfigVertex.ext hw (funext fun j ↦ ?_)
      cases hr : w.rays j with
      | nil => rfl
      | cons q _ =>
        have hqp : q = p0 := Fin.ext (by omega)
        subst hqp; exact (w.notMem_rays_of_center hw j (by rw [hr]; simp)).elim
    have huniq_vj : ∀ (w : StarConfigVertex k n) (j : Fin k),
        w.rays j = [p0] → w = u0.pushCenter p0 rfl j := fun w j hj ↦ by
      have hnc : w.center = none := by
        cases hc : w.center with
        | none => rfl
        | some q =>
          have hqp : q = p0 := Fin.ext (by omega)
          subst hqp; exact (w.notMem_rays_of_center hc j (by rw [hj]; simp)).elim
      refine StarConfigVertex.ext hnc (funext fun l ↦ ?_)
      rw [StarConfigVertex.pushCenter_rays]
      by_cases hlj : l = j
      · subst hlj; simp [hj, u0]
      · simp only [ite_eq_right_iff.mpr fun h ↦ (hlj h).elim, u0]
        cases hr : w.rays l with
        | nil => rfl
        | cons q _ =>
          have hqp : q = p0 := Fin.ext (by omega)
          subst hqp
          exact (w.disjoint_rays hlj (a := p0) (by rw [hr]; simp) (by rw [hj]; simp)).elim
    have hvalid : ∀ x, (∀ w, 0 ≤ zfun x w) ∧ (∑ w : StarConfigVertex k n, zfun x w = 1) ∧
        (Finsupp.equivFunOnFinite.symm (zfun x)).support ∈
          (starConfigGraph k n).toSimplicialComplex := fun x ↦ by
      have hz_u0 : zfun x u0 = (x p0).1 none := by simp [zfun, u0]
      have hz_vj : ∀ j : Fin k, zfun x (u0.pushCenter p0 rfl j) = (x p0).1 (some j) := fun j ↦ by
        simp only [zfun, StarConfigVertex.pushCenter_center, reduceCtorEq, ↓reduceIte,
          StarConfigVertex.pushCenter_rays]
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj, u0])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp [u0]
      have hclass : ∀ w : StarConfigVertex k n,
          w = u0 ∨ ∃ j : Fin k, w = u0.pushCenter p0 rfl j := fun w ↦ by
        cases hc : w.center with
        | some q =>
          have hqp : q = p0 := Fin.ext (by omega)
          exact Or.inl (huniq_u0 w (hqp ▸ hc))
        | none =>
          obtain ⟨j, hj, _⟩ := w.existsUnique_ray_of_ne_center (p := p0) (by simp [hc])
          cases hr : w.rays j with
          | nil => rw [hr] at hj; simp at hj
          | cons a tl =>
            have ha : a = p0 := Fin.ext (by omega)
            have htl : tl = [] := by
              cases tl with
              | nil => rfl
              | cons b _ =>
                have hnd := w.nodup_rays j; rw [hr, List.nodup_cons] at hnd
                exact (hnd.1 (by simp [Fin.ext (by omega : b.1 = a.1)])).elim
            subst ha; subst htl; exact Or.inr ⟨j, huniq_vj w j hr⟩
      refine ⟨fun w ↦ by
        rcases hclass w with rfl | ⟨j, rfl⟩
        · rw [hz_u0]; exact starGraph_coord_nonneg (x p0) none
        · rw [hz_vj j]; exact starGraph_coord_nonneg (x p0) (some j), ?_, ?_⟩
      · let e : Option (Fin k) ≃ StarConfigVertex k n :=
          Equiv.ofBijective (fun o ↦ match o with | none => u0 | some j => u0.pushCenter p0 rfl j)
            ⟨fun a b hab ↦ by
              cases a with
              | none =>
                cases b with
                | none => rfl
                | some j => have hc := congrArg StarConfigVertex.center hab; simp [u0] at hc
              | some j =>
                cases b with
                | none => have hc := congrArg StarConfigVertex.center hab; simp [u0] at hc
                | some l =>
                  congr 1; by_contra hjl
                  have hr := congrArg (fun w : StarConfigVertex k n ↦ w.rays j) hab
                  simp [hjl, u0] at hr,
             fun w ↦ by
              rcases hclass w with rfl | ⟨j, rfl⟩
              · exact ⟨none, rfl⟩
              · exact ⟨some j, rfl⟩⟩
        rw [← Fintype.sum_equiv e (fun o ↦ zfun x (e o)) (zfun x) fun _ ↦ rfl, Fintype.sum_option]
        have he_none : e none = u0 := rfl
        have he_some : ∀ j : Fin k, e (some j) = u0.pushCenter p0 rfl j := fun _ ↦ rfl
        simp_rw [he_none, he_some, hz_u0, hz_vj]
        exact starGraph_sum_coords (x p0)
      · by_cases hxc : x p0 = starCenter k
        · have hsupp : (Finsupp.equivFunOnFinite.symm (zfun x)).support = {u0} := by
            ext w
            simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
              Finset.mem_singleton]
            rcases hclass w with rfl | ⟨j, rfl⟩
            · simp [hz_u0, hxc]
            · have hne : u0.pushCenter p0 rfl j ≠ u0 := fun h ↦ by
                have hc := congrArg StarConfigVertex.center h; simp [u0] at hc
              simp [hz_vj, hxc, hne]
          rw [hsupp]; exact (starConfigGraph k n).singleton_mem_toSimplicialComplex u0
        · obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center hxc
          have hsub : (Finsupp.equivFunOnFinite.symm (zfun x)).support ⊆
              {u0, u0.pushCenter p0 rfl j} := by
            intro w hw
            simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at hw
            rcases hclass w with rfl | ⟨l, rfl⟩
            · simp
            · rw [hz_vj] at hw
              by_cases hlj : l = j
              · subst hlj; simp
              · exact (hw (starGraph_coord_eq_zero_of_ne hlj hj)).elim
          have hne : (Finsupp.equivFunOnFinite.symm (zfun x)).support.Nonempty :=
            ⟨u0.pushCenter p0 rfl j, by simp [hz_vj, hj.ne']⟩
          rw [SimpleGraph.mem_toSimplicialComplex_iff]
          refine ⟨hne, (Finset.card_le_card hsub).trans Finset.card_le_two, fun a ha b hb hab ↦ ?_⟩
          have ha' := hsub ha; have hb' := hsub hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
          rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨p0, rfl, j, rfl⟩
          · exact Or.inr ⟨p0, rfl, j, rfl⟩
          · exact (hab rfl).elim
    ⟨fun x ↦ ⟨Finsupp.equivFunOnFinite.symm (zfun x),
        TauCeti.mem_standardGeometricComplex_space_iff.mpr
          ⟨(hvalid x).1, by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact (hvalid x).2.1,
            (hvalid x).2.2⟩⟩,
      continuous_realization_iff.mpr fun w ↦ by
        have hfn : (fun x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
            (Finsupp.equivFunOnFinite.symm (zfun x)) w) = fun x ↦ zfun x w :=
          funext fun x ↦ Finsupp.equivFunOnFinite_symm_apply_apply (zfun x) w
        change Continuous fun x ↦ (Finsupp.equivFunOnFinite.symm (zfun x)) w
        rw [hfn]; dsimp only [zfun]
        split_ifs
        · exact ((continuous_apply (none : Option (Fin k))).comp
            (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
            (OrderedConfigurationSpace.continuous_eval p0)
        · have hterm : ∀ j : Fin k, Continuous
              (fun x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
                if w.rays j = [p0] then (x p0).1 (some j) else 0) := fun j ↦ by
            split_ifs
            · exact ((continuous_apply (some j)).comp
                (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
                (OrderedConfigurationSpace.continuous_eval p0)
            · exact continuous_const
          refine Finset.induction_on (Finset.univ : Finset (Fin k))
            (by simpa using continuous_const) (fun j s hj ih ↦ ?_)
          simp_rw [Finset.sum_insert hj]; exact (hterm j).add ih⟩
  else
    have hn2 : 2 ≤ n := by omega
    ⟨fun x ↦ ⟨Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn2 x),
        TauCeti.mem_standardGeometricComplex_space_iff.mpr
          ⟨(retractWeightGeTwo_valid hn2 x).1,
            by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
               exact (retractWeightGeTwo_valid hn2 x).2.1,
            (retractWeightGeTwo_valid hn2 x).2.2⟩⟩,
      continuous_realization_iff.mpr fun w ↦ by
        have hfn : (fun x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
            (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn2 x)) w) =
            fun x ↦ retractWeightGeTwo hn2 x w :=
          funext fun x ↦ Finsupp.equivFunOnFinite_symm_apply_apply _ w
        change Continuous fun x ↦ (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn2 x)) w
        rw [hfn]; exact continuous_retractWeightGeTwo hn2 w⟩

/-- Barycentric coordinate formula for `starConfigRetract k 1`. -/
lemma starConfigRetract_val_one (k : ℕ)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin 1)) (w : StarConfigVertex k 1) :
    (starConfigRetract k 1 x).1 w =
      if w.center = some (0 : Fin 1) then (x 0).1 none
      else ∑ j : Fin k, if w.rays j = [0] then (x 0).1 (some j) else 0 := by
  have h : (starConfigRetract k 1 x).1 w =
      (Finsupp.equivFunOnFinite.symm (fun w' : StarConfigVertex k 1 ↦
        if w'.center = some (0 : Fin 1) then (x 0).1 none
        else ∑ j : Fin k, if w'.rays j = [0] then (x 0).1 (some j) else 0)) w := by
    unfold starConfigRetract
    have h0 : (1 : ℕ) ≠ 0 := by decide
    simp only [h0, ↓reduceDIte]
    rfl
  rw [h, Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Barycentric coordinate formula for `starConfigRetract k n` when `2 ≤ n`. -/
lemma starConfigRetract_val_ge_two {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (w : StarConfigVertex k n) :
    (starConfigRetract k n x).1 w = retractWeightGeTwo hn x w := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h : (starConfigRetract k n x).1 w =
      (Finsupp.equivFunOnFinite.symm (retractWeightGeTwo hn x)) w := by
    unfold starConfigRetract
    simp only [h0, h1, ↓reduceDIte]
    rfl
  rw [h, Finsupp.equivFunOnFinite_symm_apply_apply]

/-- `starConfigRetract` is `S_n`-equivariant. -/
theorem starConfigRetract_smul (k n : ℕ) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    starConfigRetract k n (g • x) = g • starConfigRetract k n x := by
  by_cases h0 : n = 0
  · subst h0; have hg : g = 1 := Subsingleton.elim g 1; subst hg; simp
  · by_cases h1 : n = 1
    · subst h1; have hg : g = 1 := Subsingleton.elim g 1; subst hg; simp
    · have hn2 : 2 ≤ n := by omega
      apply Subtype.ext; ext w
      rw [smul_starConfigComplex_val, starConfigRetract_val_ge_two hn2,
        starConfigRetract_val_ge_two hn2]
      by_cases hs1 : retractParam hn2 x = 1
      · have hs1' : retractParam hn2 (g • x) = 1 := by rw [retractParam_smul, hs1]
        rw [retractWeightGeTwo_of_eq_one hn2 hs1', retractWeightGeTwo_of_eq_one hn2 hs1,
          configVertex_smul]
        by_cases hwg : w = g • configVertex x
        · subst hwg; simp
        · have hne : g⁻¹ • w ≠ configVertex x := fun h ↦ hwg (by rw [← h, smul_inv_smul])
          simp [hwg, hne]
      · by_cases hs0 : retractParam hn2 x = 0
        · have hs0' : retractParam hn2 (g • x) = 0 := by rw [retractParam_smul, hs0]
          rw [retractWeightGeTwo_of_eq_zero hn2 hs0', retractWeightGeTwo_of_eq_zero hn2 hs0,
            configVertex_smul]
          by_cases hwg : w = g • configVertex x
          · subst hwg; simp
          · have hne : g⁻¹ • w ≠ configVertex x := fun h ↦ hwg (by rw [← h, smul_inv_smul])
            simp [hwg, hne]
        · have hpos : 0 < retractParam hn2 x :=
            lt_of_le_of_ne (retractParam_nonneg hn2 x) (Ne.symm hs0)
          have hlt : retractParam hn2 x < 1 :=
            lt_of_le_of_ne (retractParam_le_one hn2 x) hs1
          have hpos' : 0 < retractParam hn2 (g • x) := by rwa [retractParam_smul]
          have hlt' : retractParam hn2 (g • x) < 1 := by rwa [retractParam_smul]
          obtain ⟨p, j, rest, hv, hj, hp⟩ := existsUnique_popVertex hn2 hpos hlt
          have hv' : (configVertex (g • x)).center = none := by rw [configVertex_smul]; simp [hv]
          have hj' : (configVertex (g • x)).rays j = g p :: rest.map g := by
            rw [configVertex_smul, StarConfigVertex.smul_rays, hj, List.map_cons]
          have hp' : starRadius ((g • x) (g p)) = minRadius (by omega) (g • x) := by
            rw [OrderedConfigurationSpace.perm_smul_apply, Equiv.Perm.inv_def,
              Equiv.symm_apply_apply, minRadius_smul, hp]
          have hpop_smul : (configVertex (g • x)).popRay hv' j (g p) (rest.map g) hj' =
              g • (configVertex x).popRay hv j p rest hj := by
            refine StarConfigVertex.ext rfl (funext fun l ↦ ?_)
            rw [StarConfigVertex.popRay_rays, StarConfigVertex.smul_rays,
              StarConfigVertex.popRay_rays, configVertex_smul, StarConfigVertex.smul_rays]
            split_ifs <;> rfl
          rw [retractWeightGeTwo_edge hn2 hpos' hlt' hp' hv' hj',
            retractWeightGeTwo_edge hn2 hpos hlt hp hv hj,
            retractParam_smul, hpop_smul, configVertex_smul]
          have hiff1 : w = g • (configVertex x).popRay hv j p rest hj ↔
              g⁻¹ • w = (configVertex x).popRay hv j p rest hj :=
            ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩
          have hiff2 : w = g • configVertex x ↔ g⁻¹ • w = configVertex x :=
            ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩
          by_cases h1w : g⁻¹ • w = (configVertex x).popRay hv j p rest hj
          · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff1.mpr h1w)).elim,
              ite_eq_left_iff.mpr fun h ↦ (h h1w).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (h1w (hiff1.mp h)).elim,
              ite_eq_right_iff.mpr fun h ↦ (h1w h).elim]
            by_cases h2w : g⁻¹ • w = configVertex x
            · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff2.mpr h2w)).elim,
                ite_eq_left_iff.mpr fun h ↦ (h h2w).elim]
            · rw [ite_eq_right_iff.mpr fun h ↦ (h2w (hiff2.mp h)).elim,
                ite_eq_right_iff.mpr fun h ↦ (h2w h).elim]

/-- Left-inverse property of the strong deformation retraction:
`starConfigRetract k n (starConfigEmbed k n y) = y` on the nose for every `y ∈ |K_n(Γ_k)|`. -/
theorem starConfigRetract_embed (k n : ℕ) (y : StarConfigComplexSpace k n) :
    starConfigRetract k n (starConfigEmbed k n y) = y := by
  by_cases h0 : n = 0
  · subst h0
    apply Subtype.ext; ext w
    have huniq : Unique (StarConfigVertex k 0) :=
      { default := ⟨none, fun _ ↦ [],
          by simp [List.flatMap_eq_nil_iff.mpr fun (_ : Fin k) _ ↦ rfl], fun p ↦ Fin.elim0 p⟩
        uniq := fun v ↦ StarConfigVertex.ext
          (by cases h : v.center with | none => rfl | some p => exact Fin.elim0 p)
          (funext fun j ↦ by cases h : v.rays j with | nil => rfl | cons p _ => exact Fin.elim0 p) }
    have h1 := (TauCeti.mem_standardGeometricComplex_space_iff.mp
      (starConfigRetract k 0 (starConfigEmbed k 0 y)).2).2.1
    have h2 := (TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).2.1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_unique] at h1 h2
    rw [Subsingleton.elim w default, h1, h2]
  · by_cases h1 : n = 1
    · subst h1
      apply Subtype.ext; ext w
      rw [starConfigRetract_val_one]
      by_cases hwc : w.center = some (0 : Fin 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hwc).elim, starConfigEmbed_coord]
        have hw_uniq : ∀ w' : StarConfigVertex k 1,
            w'.center = some (0 : Fin 1) ↔ w' = w := fun w' ↦
          ⟨fun h ↦ StarConfigVertex.ext (h.trans hwc.symm) (funext fun j ↦ by
            cases hr1 : w'.rays j with
            | nil =>
              cases hr2 : w.rays j with
              | nil => rfl
              | cons q _ =>
                exact (w.notMem_rays_of_center hwc j
                  (by rw [hr2, Subsingleton.elim q 0]; simp)).elim
            | cons q _ =>
              exact (w'.notMem_rays_of_center h j
                (by rw [hr1, Subsingleton.elim q 0]; simp)).elim),
           fun h ↦ h ▸ hwc⟩
        rw [Finset.sum_eq_single w]
        · rw [vertexParticleCoord_center hwc]; simp
        · intro w' _ hne
          obtain ⟨j, hj, _⟩ := w'.existsUnique_ray_of_ne_center (mt (hw_uniq w').mp hne)
          rw [vertexParticleCoord_ray_none hj]; simp
        · intro h; exact (h (Finset.mem_univ w)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hwc h).elim]
        obtain ⟨j₀, hj₀, _⟩ := w.existsUnique_ray_of_ne_center hwc
        have hray_eq : ∀ l : Fin k, w.rays l = [0] ↔ l = j₀ := fun l ↦
          ⟨fun hl ↦ by by_contra hne; exact w.disjoint_rays hne (by rw [hl]; simp) hj₀,
           fun hlj ↦ by
            subst hlj
            cases hr : w.rays l with
            | nil => rw [hr] at hj₀; simp at hj₀
            | cons a tl =>
              have ha : a = 0 := Subsingleton.elim a 0
              have htl : tl = [] := by
                cases tl with
                | nil => rfl
                | cons b _ =>
                  have hnd := w.nodup_rays l; rw [hr, List.nodup_cons] at hnd
                  exact (hnd.1 (by simp [Subsingleton.elim b a])).elim
              rw [ha, htl]⟩
        rw [Finset.sum_eq_single j₀ (fun l _ hlj ↦ by simp [hray_eq l, hlj])
          (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ((hray_eq j₀).mpr rfl)).elim, starConfigEmbed_coord]
        rw [Finset.sum_eq_single w]
        · rw [vertexParticleCoord_ray_some hj₀]; simp
        · intro w' _ hne
          by_cases hc' : w'.center = some (0 : Fin 1)
          · rw [vertexParticleCoord_center hc']; simp
          · obtain ⟨j', hj', _⟩ := w'.existsUnique_ray_of_ne_center hc'
            have hjne : j' ≠ j₀ := fun heq ↦ by
              subst heq; apply hne
              refine StarConfigVertex.ext ?_ (funext fun l ↦ ?_)
              · cases hc1 : w'.center with
                | none =>
                  cases hc2 : w.center with
                  | none => rfl
                  | some q => exact (hwc (by rw [hc2, Subsingleton.elim q 0])).elim
                | some q => exact (hc' (by rw [hc1, Subsingleton.elim q 0])).elim
              · by_cases hlj : l = j'
                · subst hlj
                  have h1' : w'.rays l = [0] := by
                    cases hr : w'.rays l with
                    | nil => rw [hr] at hj'; simp at hj'
                    | cons a tl =>
                      have ha : a = 0 := Subsingleton.elim a 0
                      have htl : tl = [] := by
                        cases tl with
                        | nil => rfl
                        | cons b _ =>
                          have hnd := w'.nodup_rays l; rw [hr, List.nodup_cons] at hnd
                          exact (hnd.1 (by simp [Subsingleton.elim b a])).elim
                      rw [ha, htl]
                  rw [h1', (hray_eq l).mpr rfl]
                · have h1' : w'.rays l = [] := by
                    cases hr : w'.rays l with
                    | nil => rfl
                    | cons a _ =>
                      exact (w'.disjoint_rays hlj (by rw [hr]; simp)
                        (Subsingleton.elim (0 : Fin 1) a ▸ hj')).elim
                  have h2' : w.rays l = [] := by
                    cases hr : w.rays l with
                    | nil => rfl
                    | cons a _ =>
                      exact (w.disjoint_rays hlj (by rw [hr]; simp)
                        (Subsingleton.elim (0 : Fin 1) a ▸ hj₀)).elim
                  rw [h1', h2']
            rw [vertexParticleCoord_ray_some hj']; simp [hjne.symm]
        · intro h; exact (h (Finset.mem_univ w)).elim
    · have hn2 : 2 ≤ n := by omega
      let x := starConfigEmbed k n y
      apply Subtype.ext; ext w
      rw [starConfigRetract_val_ge_two hn2]
      rcases starConfigComplex_cases y with ⟨w₀, hw₀1, hzero⟩ |
          ⟨u, v, p₀, hp₀, j₀, rfl, hu_pos, hv_pos, huv_sum, hzero⟩
      · have hx_coord : ∀ p u', (x p).1 u' = vertexParticleCoord w₀ p u' := fun p u' ↦ by
          rw [starConfigEmbed_coord,
            Finset.sum_eq_single w₀ (fun w' _ hne ↦ by simp [hzero w' hne])
              (fun h ↦ (h (Finset.mem_univ w₀)).elim), hw₀1, one_mul]
        have hx_cv : configVertex x = w₀ := by
          refine StarConfigVertex.ext ?_ (funext fun j ↦ ?_)
          · cases hc : w₀.center with
            | none =>
              rw [configVertex_center_none_iff]
              intro p hp
              obtain ⟨j, hj, _⟩ := w₀.existsUnique_ray_of_ne_center (by simp [hc])
              have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hp
              rw [hx_coord, vertexParticleCoord_ray_some hj, starCenter_val_some] at h
              simp only [↓reduceIte] at h
              linarith [raySlotRadius_ge_two_thirds (m := (w₀.rays j).length)
                (a := (w₀.rays j).idxOf p) h1]
            | some p =>
              rw [configVertex_center_iff]
              apply Subtype.ext; ext a; rw [hx_coord, vertexParticleCoord_center hc]
              cases a <;> simp
          · rw [configVertex_rays]
            refine list_eq_of_pairwise_lt (r := fun p ↦ starRadius (x p))
              (pairwise_lt_configRayList x j) ?_ fun p ↦ ?_
            · refine List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlti ↦ ?_
              have h1m := List.getElem_mem hi₁; have h2m := List.getElem_mem hi₂
              have hlen : 0 < (w₀.rays j).length := by omega
              have hr1 : starRadius (x (w₀.rays j)[i₁]) =
                  raySlotRadius n (w₀.rays j).length i₁ := by
                rw [starRadius_def, hx_coord, vertexParticleCoord_ray_none h1m,
                  (w₀.nodup_rays j).idxOf_getElem i₁ hi₁]; ring
              have hr2 : starRadius (x (w₀.rays j)[i₂]) =
                  raySlotRadius n (w₀.rays j).length i₂ := by
                rw [starRadius_def, hx_coord, vertexParticleCoord_ray_none h2m,
                  (w₀.nodup_rays j).idxOf_getElem i₂ hi₂]; ring
              rw [hr1, hr2]; exact raySlotRadius_strictMono h1 hlen hlti
            · rw [mem_configRayList, hx_coord]
              by_cases hpc : w₀.center = some p
              · rw [vertexParticleCoord_center hpc]; simp [w₀.notMem_rays_of_center hpc j]
              · obtain ⟨jp, hjp, _⟩ := w₀.existsUnique_ray_of_ne_center hpc
                rw [vertexParticleCoord_ray_some hjp]
                by_cases hjj : j = jp
                · subst hjj; simp only [↓reduceIte, hjp, iff_true]
                  linarith [raySlotRadius_ge_two_thirds (m := (w₀.rays j).length)
                    (a := (w₀.rays j).idxOf p) h1]
                · have hnot : p ∉ w₀.rays j := fun hj ↦ w₀.disjoint_rays hjj hj hjp
                  simp [hjj, hnot]
        cases hc : w₀.center with
        | some p =>
          have hs0 : retractParam hn2 x = 0 :=
            (retractParam_eq_zero_iff hn2 x).mpr
              ⟨p, (configVertex_center_iff x p).mp (hx_cv.symm ▸ hc)⟩
          rw [retractWeightGeTwo_of_eq_zero hn2 hs0, hx_cv]
          by_cases hww : w = w₀
          · subst hww; simp [hw₀1]
          · simp [hww, hzero w hww]
        | none =>
          have hall_ge : ∀ p : Fin n, (2 / 3 : ℝ) ≤ starRadius (x p) := fun p ↦ by
            obtain ⟨j, hj, _⟩ := w₀.existsUnique_ray_of_ne_center (by simp [hc])
            rw [starRadius_def, hx_coord, vertexParticleCoord_ray_none hj]
            linarith [raySlotRadius_ge_two_thirds (m := (w₀.rays j).length)
              (a := (w₀.rays j).idxOf p) h1]
          have hmin_ge : (2 / 3 : ℝ) ≤ minRadius (by omega) x := le_minRadius _ hall_ge
          have hsec_ge : (2 / 3 : ℝ) ≤ secondMinRadius hn2 x :=
            le_secondMinRadius hn2 fun p _ _ ↦ (hall_ge p).trans (le_max_left _ _)
          have hs1 : retractParam hn2 x = 1 := by
            rw [retractParam_def, min_eq_left hsec_ge]
            exact min_eq_left ((one_le_div (by norm_num)).mpr hmin_ge)
          rw [retractWeightGeTwo_of_eq_one hn2 hs1, hx_cv]
          by_cases hww : w = w₀
          · subst hww; simp [hw₀1]
          · simp [hww, hzero w hww]
      · let v := u.pushCenter p₀ hp₀ j₀
        have huv : u ≠ v := fun h ↦ by
          have hc := congrArg StarConfigVertex.center h; simp [v, hp₀] at hc
        have hx_edge : ∀ p a, (x p).1 a =
            y.1 u * vertexParticleCoord u p a + y.1 v * vertexParticleCoord v p a := fun p a ↦ by
          rw [starConfigEmbed_coord,
            ← Finset.sum_subset (s₁ := {u, v}) (Finset.subset_univ _) fun w' _ hw' ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
              simp [hzero w' hw'.1 hw'.2],
            Finset.sum_pair huv]
        have hr_p₀ : starRadius (x p₀) = y.1 v * (2 / 3 : ℝ) := by
          have hjv : p₀ ∈ v.rays j₀ := by simp [v]
          have hidx0 : (v.rays j₀).idxOf p₀ = 0 := by simp [v]
          rw [starRadius_def, hx_edge, vertexParticleCoord_center hp₀,
            vertexParticleCoord_ray_none hjv, hidx0, raySlotRadius_zero h1]; linarith
        have hr_other : ∀ q ≠ p₀, (2 / 3 : ℝ) ≤ starRadius (x q) := fun q hq ↦ by
          have hnc : u.center ≠ some q := by rw [hp₀]; exact fun h ↦ hq (Option.some.inj h).symm
          obtain ⟨j, hj, _⟩ := u.existsUnique_ray_of_ne_center hnc
          have hjv : q ∈ v.rays j := by
            simp only [v, StarConfigVertex.pushCenter_rays]; split_ifs with hjj
            · subst hjj; exact List.mem_cons_of_mem _ hj
            · exact hj
          rw [starRadius_def, hx_edge, vertexParticleCoord_ray_none hj,
            vertexParticleCoord_ray_none hjv]
          have h1' := raySlotRadius_ge_two_thirds (m := (u.rays j).length)
            (a := (u.rays j).idxOf q) h1
          have h2' := raySlotRadius_ge_two_thirds (m := (v.rays j).length)
            (a := (v.rays j).idxOf q) h1
          nlinarith
        have hmin_eq : minRadius (by omega) x = y.1 v * (2 / 3 : ℝ) := by
          apply le_antisymm (by rw [← hr_p₀]; exact minRadius_le _ x p₀)
          refine le_minRadius _ fun q ↦ ?_
          by_cases hq : q = p₀
          · subst hq; exact hr_p₀.ge
          · linarith [hr_other q hq]
        have hsec_ge : (2 / 3 : ℝ) ≤ secondMinRadius hn2 x :=
          le_secondMinRadius hn2 fun a b hne ↦ by
            by_cases ha : a = p₀
            · subst ha; exact (hr_other b hne.symm).trans (le_max_right _ _)
            · exact (hr_other a ha).trans (le_max_left _ _)
        have hs_eq : retractParam hn2 x = y.1 v := by
          rw [retractParam_def, hmin_eq, min_eq_left hsec_ge,
            mul_div_cancel_right₀ _ (by norm_num)]
          exact min_eq_right (by linarith)
        have hpos_s : 0 < retractParam hn2 x := by linarith
        have hlt_s : retractParam hn2 x < 1 := by linarith
        have hx_cv : configVertex x = v := by
          refine StarConfigVertex.ext ?_ (funext fun j ↦ ?_)
          · change (configVertex x).center = none
            rw [configVertex_center_none_iff]
            intro q hq
            have hr0 : starRadius (x q) = 0 := by rw [hq, starRadius_starCenter]
            by_cases hqp : q = p₀
            · subst hqp; linarith
            · linarith [hr_other q hqp]
          · rw [configVertex_rays]
            have hmem_iff : ∀ q : Fin n, q ∈ configRayList x j ↔ q ∈ v.rays j := fun q ↦ by
              rw [mem_configRayList, hx_edge]
              by_cases hqp : q = p₀
              · subst hqp
                have hjv : q ∈ v.rays j₀ := by simp [v]
                have hidx0 : (v.rays j₀).idxOf q = 0 := by simp [v]
                rw [vertexParticleCoord_center hp₀, vertexParticleCoord_ray_some hjv,
                  hidx0, raySlotRadius_zero h1]
                by_cases hjj : j = j₀
                · subst hjj; simp only [mul_zero, zero_add, ↓reduceIte, hjv, iff_true]; nlinarith
                · have hnot : q ∉ v.rays j := fun h ↦ v.disjoint_rays hjj h hjv
                  simp [hjj, hnot]
              · have hnc : u.center ≠ some q := by
                  rw [hp₀]; exact fun h ↦ hqp (Option.some.inj h).symm
                obtain ⟨jq, hjq, _⟩ := u.existsUnique_ray_of_ne_center hnc
                have hjvq : q ∈ v.rays jq := by
                  simp only [v, StarConfigVertex.pushCenter_rays]; split_ifs with hjj
                  · subst hjj; exact List.mem_cons_of_mem _ hjq
                  · exact hjq
                rw [vertexParticleCoord_ray_some hjq, vertexParticleCoord_ray_some hjvq]
                by_cases hjj : j = jq
                · subst hjj; simp only [↓reduceIte, hjvq, iff_true]
                  have h1' := raySlotRadius_ge_two_thirds (m := (u.rays j).length)
                    (a := (u.rays j).idxOf q) h1
                  have h2' := raySlotRadius_ge_two_thirds (m := (v.rays j).length)
                    (a := (v.rays j).idxOf q) h1
                  nlinarith
                · have hnot : q ∉ v.rays j := fun h ↦ v.disjoint_rays hjj h hjvq
                  simp [hjj, hnot]
            refine list_eq_of_pairwise_lt (r := fun q ↦ starRadius (x q))
              (pairwise_lt_configRayList x j) ?_ hmem_iff
            refine List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlti ↦ ?_
            have hq₁ : (v.rays j)[i₁] ∈ v.rays j := List.getElem_mem hi₁
            have hq₂ : (v.rays j)[i₂] ∈ v.rays j := List.getElem_mem hi₂
            have hqne : (v.rays j)[i₁] ≠ (v.rays j)[i₂] := fun h ↦
              hlti.ne ((List.Nodup.getElem_inj_iff (v.nodup_rays j)).mp h)
            by_cases h1p : (v.rays j)[i₁] = p₀
            · rw [h1p]; linarith [hr_other (v.rays j)[i₂] (fun h ↦ hqne (h1p.trans h.symm))]
            · by_cases h2p : (v.rays j)[i₂] = p₀
              · exfalso
                have hjj : j = j₀ := by
                  by_contra hne
                  exact v.disjoint_rays hne (h2p ▸ hq₂) (by simp [v])
                subst hjj
                have hi₂0 : i₂ = 0 := by
                  have h0 : (v.rays j)[0]'(by omega) = p₀ := by simp [v]
                  exact (List.Nodup.getElem_inj_iff (v.nodup_rays j)).mp (h2p.trans h0.symm)
                omega
              · have huq_of : ∀ q ∈ v.rays j, q ≠ p₀ → q ∈ u.rays j := fun q hqv hqp ↦ by
                  have hray : v.rays j = if j = j₀ then p₀ :: u.rays j₀ else u.rays j :=
                    StarConfigVertex.pushCenter_rays u p₀ hp₀ j₀ j
                  rw [hray] at hqv
                  split_ifs at hqv with hjj
                  · subst hjj; exact (List.mem_cons.mp hqv).resolve_left hqp
                  · exact hqv
                have huq₁ : (v.rays j)[i₁] ∈ u.rays j := huq_of _ hq₁ h1p
                have huq₂ : (v.rays j)[i₂] ∈ u.rays j := huq_of _ hq₂ h2p
                have hlen_u : 0 < (u.rays j).length := List.length_pos_of_mem huq₁
                have hlen_v : 0 < (v.rays j).length := List.length_pos_of_mem hq₁
                have hidx_v : (v.rays j).idxOf (v.rays j)[i₁] <
                    (v.rays j).idxOf (v.rays j)[i₂] := by
                  rw [(v.nodup_rays j).idxOf_getElem i₁ hi₁,
                    (v.nodup_rays j).idxOf_getElem i₂ hi₂]; exact hlti
                have hidx_u : (u.rays j).idxOf (v.rays j)[i₁] <
                    (u.rays j).idxOf (v.rays j)[i₂] := by
                  have hray : v.rays j = if j = j₀ then p₀ :: u.rays j₀ else u.rays j :=
                    StarConfigVertex.pushCenter_rays u p₀ hp₀ j₀ j
                  have hidx_v' :
                      (if j = j₀ then p₀ :: u.rays j₀ else u.rays j).idxOf (v.rays j)[i₁] <
                      (if j = j₀ then p₀ :: u.rays j₀ else u.rays j).idxOf (v.rays j)[i₂] :=
                    hray ▸ hidx_v
                  split_ifs at hidx_v' with hjj
                  · subst hjj
                    rw [List.idxOf_cons_ne _ (Ne.symm h1p),
                      List.idxOf_cons_ne _ (Ne.symm h2p)] at hidx_v'
                    omega
                  · exact hidx_v'
                have hru := raySlotRadius_strictMono h1 hlen_u hidx_u
                have hrv := raySlotRadius_strictMono h1 hlen_v hidx_v
                rw [starRadius_def, starRadius_def, hx_edge, hx_edge,
                  vertexParticleCoord_ray_none huq₁, vertexParticleCoord_ray_none hq₁,
                  vertexParticleCoord_ray_none huq₂, vertexParticleCoord_ray_none hq₂]
                nlinarith
        have hv_c : (configVertex x).center = none := by rw [hx_cv]; rfl
        have hv_j : (configVertex x).rays j₀ = p₀ :: u.rays j₀ := by rw [hx_cv]; simp [v]
        have hpop_u : (configVertex x).popRay hv_c j₀ p₀ (u.rays j₀) hv_j = u := by
          refine StarConfigVertex.ext (by simp [hp₀]) (funext fun j ↦ ?_)
          rw [StarConfigVertex.popRay_rays, hx_cv]
          simp only [v, StarConfigVertex.pushCenter_rays]
          split_ifs with hjj
          · subst hjj; rfl
          · rfl
        rw [retractWeightGeTwo_edge hn2 hpos_s hlt_s (hr_p₀.trans hmin_eq.symm) hv_c hv_j w,
          hpop_u, hx_cv, hs_eq]
        by_cases hwu : w = u
        · subst hwu; simp only [↓reduceIte]; linarith
        · by_cases hwv : w = v
          · subst hwv; simp [hwu]
          · simp [hwu, hwv, hzero w hwu hwv]

end Retraction

end StarGraphConfig

end Papers.arxiv_2401_13821
