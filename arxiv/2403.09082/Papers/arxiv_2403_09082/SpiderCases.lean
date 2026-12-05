module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruonan Li, Ruhui Lu, Xueli Su, Shenggui
   Zhang, "The absence of monochromatic triangle implies various properly colored spanning
   trees", arXiv:2403.09082 (v3), https://arxiv.org/abs/2403.09082, DOI:
   https://doi.org/10.1016/j.disc.2026.115131. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09082.Defs
public import Papers.arxiv_2403_09082.ExtensibleStructures
public import Papers.arxiv_2403_09082.RamseyAndTrees

/-!
# Spider Embedding, Octopus Claim, Bowtie Claims, and Case 1 of Theorem 2

Formalization of Section 4 (Part 2a) of Ruonan Li, Ruhui Lu, Xueli Su, and Shenggui Zhang,
*"The absence of monochromatic triangle implies various properly colored spanning trees"*
(`arXiv:2403.09082v3`, *Discrete Mathematics*, DOI `10.1016/j.disc.2026.115131`).

## Main declarations

- `hasProperlyColoredCopy_spiderGraph_of_legs`: assembling `k` properly colored leg paths sharing
  only their start vertex with pairwise distinct first-edge colors into a properly colored copy of
  `SpiderGraph ℓ`.
- `claim_octopus`: extending a nice octopus $O^*_{\ell_2,\dots,\ell_k}$ to
  a properly colored spanning spider with leg lengths $\ell_1, \dots, \ell_k$.
- `claim_color_once`: in a mono-$C_3$-free, nice-bowtie-free complete
  graph, each vertex has at most one color of monochromatic degree at least `2`.
- `claim_degenerate`: if every vertex `u` has monochromatic degree at
  least `4` in color `f u` and there is no nice bowtie, then every edge `u v` has color `f u` or
  `f v`.
- `exists_maximal_disjoint_bowties`: existence of a maximal collection of pairwise vertex-disjoint
  nice bowties.
- `thm_k_spider_case1`: Case 1 of Theorem 2 (`s ≥ g(S_k, C_3) + 1` vertex-disjoint nice bowties).
- `directedTreeStar_to_niceOctopus`: translating a directed tree star $T^*_{\ell_2,\dots,\ell_k}$
  in the auxiliary digraph back into a nice octopus $O^*_{\ell_2,\dots,\ell_k}$ in `G`.

## Source correspondence

- `main-submit.tex` (`arXiv:2403.09082v3`): Section 4 Part 2,
  lines 412–454 (Case 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09082

open SimpleGraph Finset

section Helpers

variable {V K : Type*}

private theorem top_get_congr {C : TopEdgeLabeling V K} {a a' b b' : V}
    (ha : a = a') (hb : b = b') (h1 : a ≠ b) (h2 : a' ≠ b') :
    C.get a b h1 = C.get a' b' h2 := by
  subst ha; subst hb; rfl

private theorem top_get_symm (C : TopEdgeLabeling V K) {u v : V} (h : u ≠ v) :
    C.get u v h = C.get v u h.symm :=
  EdgeLabeling.get_comm v u h

private theorem centerEdge_of_monoTriangleFree {C : TopEdgeLabeling V K}
    (hC : IsMonoTriangleFree C) {v u₁ u₂ : V} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂) (h12 : u₁ ≠ u₂)
    (heq : C.get v u₁ hv1 = C.get v u₂ hv2) : IsCenterEdge C u₁ u₂ v := by
  have hne : C.get u₁ u₂ h12 ≠ C.get v u₁ hv1 := fun h ↦
    hC.ne_third hv1 h12 hv2.symm (heq.trans (top_get_symm C hv2) |>.symm ▸ h.symm)
      (heq.trans (top_get_symm C hv2))
  refine isCenterEdge_iff.mpr ⟨h12, hv1.symm, hv2.symm, ?_, ?_⟩
  · intro h; exact hne (h.trans (top_get_symm C hv1.symm))
  · intro h; exact hne ((h.trans (top_get_symm C hv2.symm)).trans heq.symm)

private theorem lem_merge_triangle_finset {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u₁ u₂ u₃ : V} (hS : IsCenterEdge C u₂ u₃ u₁) {F : Finset V}
    (hdisj : u₁ ∉ F ∧ u₂ ∉ F ∧ u₃ ∉ F) :
    ∃ P : List V, IsPCPathList C P ∧ P.head? = some u₁ ∧ P.length = 3 + F.card ∧
      (∀ z : V, z ∈ P ↔ z = u₁ ∨ z = u₂ ∨ z = u₃ ∨ z ∈ F) ∧
      ∀ (h1 : 1 < P.length) (h01 : u₁ ≠ P[1]'h1) (hu₁₂ : u₁ ≠ u₂) (hu₁₃ : u₁ ≠ u₃),
        C.get u₁ (P[1]'h1) h01 = C.get u₁ u₂ hu₁₂ ∨
          C.get u₁ (P[1]'h1) h01 = C.get u₁ u₃ hu₁₃ := by
  by_cases hle : F.card ≤ 2
  · exact lem_merge_triangle_set_le_two hC hS hdisj hle
  · have h3 : 3 ≤ F.card := by omega
    obtain ⟨v₁, rest, v₂, v₃, hY, hYlen, hYmem⟩ := lem_spanning_nice_shovel_on_finset hC h3
    have hdisjY : ∀ z, z = u₁ ∨ z = u₂ ∨ z = u₃ → z ∉ v₁ :: rest ∧ z ≠ v₂ ∧ z ≠ v₃ := by
      intro z hz
      have hzF : z ∉ F := by rcases hz with rfl | rfl | rfl <;> tauto
      refine ⟨fun h ↦ hzF ((hYmem z).mpr (.inl h)),
        fun h ↦ hzF ((hYmem z).mpr (.inr (.inl h))),
        fun h ↦ hzF ((hYmem z).mpr (.inr (.inr h)))⟩
    obtain ⟨P, hP, hhead, hlen, hmem, hcol⟩ := lem_merge_triangle_nice_shovel hC hS hY hdisjY
    refine ⟨P, hP, hhead, by omega, fun z ↦ ?_, hcol⟩
    rw [hmem z, hYmem z]

private def sliceOff {m : ℕ} (r : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), r j

private def slicePart {m : ℕ} (L : List V) (r : Fin m → ℕ) (i : Fin m) : List V :=
  (L.drop (sliceOff r i)).take (r i)

private lemma sliceOff_add_le_sum {m : ℕ} (r : Fin m → ℕ) (i : Fin m) :
    sliceOff r i + r i ≤ ∑ j : Fin m, r j := by
  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
  have h1 : ∑ j ∈ insert i (Finset.univ.filter (· < i)), r j ≤ ∑ j : Fin m, r j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert hmem] at h1
  unfold sliceOff; omega

private lemma sliceOff_add_le_of_lt {m : ℕ} (r : Fin m → ℕ) {i j : Fin m} (hij : i < j) :
    sliceOff r i + r i ≤ sliceOff r j := by
  have hmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.elim (fun h ↦ h ▸ hij) fun h ↦ lt_trans h hij
  have h1 := Finset.sum_le_sum_of_subset (f := r) hsub
  rw [Finset.sum_insert hmem] at h1
  unfold sliceOff; omega

private lemma slicePart_length {m : ℕ} {L : List V} {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ L.length) (i : Fin m) :
    (slicePart L r i).length = r i := by
  have hle : sliceOff r i + r i ≤ L.length := (sliceOff_add_le_sum r i).trans hsum
  simp only [slicePart, List.length_take, List.length_drop]; omega

private lemma slicePart_nodup {m : ℕ} {L : List V} (hnd : L.Nodup) (r : Fin m → ℕ) (i : Fin m) :
    (slicePart L r i).Nodup :=
  (hnd.sublist (List.drop_sublist _ L)).sublist (List.take_sublist _ _)

private lemma slicePart_subset {m : ℕ} {L : List V} (r : Fin m → ℕ) (i : Fin m) :
    ∀ z ∈ slicePart L r i, z ∈ L :=
  fun _ hz ↦ List.mem_of_mem_drop (List.mem_of_mem_take hz)

private lemma slicePart_disjoint {m : ℕ} {L : List V} (hnd : L.Nodup) {r : Fin m → ℕ}
    (hsum : ∑ j : Fin m, r j ≤ L.length) {i j : Fin m} (hij : i ≠ j) :
    List.Disjoint (slicePart L r i) (slicePart L r j) := by
  intro z hzi hzj
  obtain ⟨t₁, ht₁, hz₁⟩ := List.getElem_of_mem hzi
  obtain ⟨t₂, ht₂, hz₂⟩ := List.getElem_of_mem hzj
  have hl₁ := slicePart_length hsum i
  have hl₂ := slicePart_length hsum j
  have hg₁ : (slicePart L r i)[t₁]'ht₁ =
      L[sliceOff r i + t₁]'(by have := sliceOff_add_le_sum r i; omega) := by
    simp only [slicePart, List.getElem_take, List.getElem_drop]
  have hg₂ : (slicePart L r j)[t₂]'ht₂ =
      L[sliceOff r j + t₂]'(by have := sliceOff_add_le_sum r j; omega) := by
    simp only [slicePart, List.getElem_take, List.getElem_drop]
  rw [hg₁] at hz₁; rw [hg₂] at hz₂
  have hlt₁ : sliceOff r i + t₁ < L.length := by have := sliceOff_add_le_sum r i; omega
  have hlt₂ : sliceOff r j + t₂ < L.length := by have := sliceOff_add_le_sum r j; omega
  have heq : (⟨sliceOff r i + t₁, hlt₁⟩ : Fin L.length) = ⟨sliceOff r j + t₂, hlt₂⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) (hz₁.trans hz₂.symm)
  have heq' : sliceOff r i + t₁ = sliceOff r j + t₂ := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := sliceOff_add_le_of_lt r hlt; omega
  · have := sliceOff_add_le_of_lt r hgt; omega

end Helpers

section SpiderAssemblyAndOctopus

variable {V K : Type*}

/-- Assembling `k` properly colored leg paths starting at `v₀`, pairwise intersecting only at `v₀`,
with pairwise distinct first-edge colors at `v₀`, into a properly colored copy of `SpiderGraph ℓ`.
-/
theorem hasProperlyColoredCopy_spiderGraph_of_legs {k : ℕ} {ℓ : Fin k → ℕ}
    (hℓ_pos : ∀ i, 1 ≤ ℓ i) {C : TopEdgeLabeling V K} {v₀ : V} {P : Fin k → List V}
    (hP : ∀ i, IsPCPathList C (P i))
    (hhead : ∀ i, (P i).head? = some v₀)
    (hlen : ∀ i, (P i).length = ℓ i + 1)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∈ P j → z = v₀)
    (hfirst : ∀ i j, i ≠ j →
      ∀ (h₁ : v₀ ≠ (P i)[1]'(by rw [hlen i]; have := hℓ_pos i; omega))
        (h₂ : v₀ ≠ (P j)[1]'(by rw [hlen j]; have := hℓ_pos j; omega)),
        C.get v₀ ((P i)[1]'(by rw [hlen i]; have := hℓ_pos i; omega)) h₁ ≠
          C.get v₀ ((P j)[1]'(by rw [hlen j]; have := hℓ_pos j; omega)) h₂) :
    HasProperlyColoredCopy C (SpiderGraph ℓ) := by
  have h0 : ∀ i, (P i)[0]'(by rw [hlen i]; omega) = v₀ := fun i ↦
    (hP i).getElem_zero_eq_of_head? (hhead i)
  let g : Option (Σ i : Fin k, Fin (ℓ i)) → V
    | none => v₀
    | some ⟨i, j⟩ => (P i)[j.1 + 1]'(by rw [hlen i]; omega)
  have hg_inj : Function.Injective g := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some p =>
        rcases p with ⟨i, j⟩
        have hzero : (P i)[0]'(by rw [hlen i]; omega) = (P i)[j.1 + 1]'(by rw [hlen i]; omega) :=
          (h0 i).trans hab
        have hidx := (hP i).nodup.getElem_inj_iff.mp hzero
        omega
    | some p =>
      rcases p with ⟨i₁, j₁⟩
      cases b with
      | none =>
        have hzero : (P i₁)[j₁.1 + 1]'(by rw [hlen i₁]; omega) =
            (P i₁)[0]'(by rw [hlen i₁]; omega) := hab.trans (h0 i₁).symm
        have hidx := (hP i₁).nodup.getElem_inj_iff.mp hzero
        omega
      | some q =>
        rcases q with ⟨i₂, j₂⟩
        by_cases hi : i₁ = i₂
        · subst hi
          have hab' : (P i₁)[j₁.1 + 1]'(by rw [hlen i₁]; omega) =
              (P i₁)[j₂.1 + 1]'(by rw [hlen i₁]; omega) := hab
          have hidx := (hP i₁).nodup.getElem_inj_iff.mp hab'
          exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hidx))))
        · have hab' : (P i₁)[j₁.1 + 1]'(by rw [hlen i₁]; omega) =
              (P i₂)[j₂.1 + 1]'(by rw [hlen i₂]; omega) := hab
          have hv0 : (P i₁)[j₁.1 + 1]'(by rw [hlen i₁]; omega) = v₀ :=
            hdisj i₁ i₂ hi _ (List.getElem_mem _) (hab' ▸ List.getElem_mem _)
          have hidx := (hP i₁).nodup.getElem_inj_iff.mp (hv0.trans (h0 i₁).symm)
          omega
  let f : Copy (SpiderGraph ℓ) ⊤ :=
    { toHom := ⟨g, fun hadj ↦ hg_inj.ne hadj.ne⟩, injective' := hg_inj }
  refine hasProperlyColoredCopy_iff.mpr ⟨f, copyIsProperlyColored_iff.mpr ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  cases v with
  | none =>
    cases w₁ with
    | none => exact ((SpiderGraph ℓ).loopless.irrefl none h₁).elim
    | some p₁ =>
      cases w₂ with
      | none => exact ((SpiderGraph ℓ).loopless.irrefl none h₂).elim
      | some p₂ =>
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
        have hj₁ : j₁.1 = 0 := (spiderGraph_adj_none_some ℓ ⟨i₁, j₁⟩).mp h₁
        have hj₂ : j₂.1 = 0 := (spiderGraph_adj_none_some ℓ ⟨i₂, j₂⟩).mp h₂
        by_cases hi : i₁ = i₂
        · subst hi
          exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext (hj₁.trans hj₂.symm))))
        · exfalso
          have hg1 : g (some ⟨i₁, j₁⟩) = (P i₁)[1]'(by rw [hlen i₁]; have := hℓ_pos i₁; omega) := by
            simp only [g]; congr 1; omega
          have hg2 : g (some ⟨i₂, j₂⟩) = (P i₂)[1]'(by rw [hlen i₂]; have := hℓ_pos i₂; omega) := by
            simp only [g]; congr 1; omega
          have hne1 : v₀ ≠ (P i₁)[1]'(by rw [hlen i₁]; have := hℓ_pos i₁; omega) :=
            hg1 ▸ hg_inj.ne h₁.ne
          have hne2 : v₀ ≠ (P i₂)[1]'(by rw [hlen i₂]; have := hℓ_pos i₂; omega) :=
            hg2 ▸ hg_inj.ne h₂.ne
          refine hfirst i₁ i₂ hi hne1 hne2 ?_
          have hc' : C.get (g none) (g (some ⟨i₁, j₁⟩)) (hg_inj.ne h₁.ne) =
              C.get (g none) (g (some ⟨i₂, j₂⟩)) (hg_inj.ne h₂.ne) := hcol
          exact (top_get_congr rfl hg1.symm hne1 _).trans
            (hc'.trans (top_get_congr rfl hg2 _ hne2))
  | some p =>
    rcases p with ⟨i, j⟩
    have hpos_spec : ∀ w, (SpiderGraph ℓ).Adj (some ⟨i, j⟩) w →
        ∃ m : ℕ, ∃ (hm : m < (P i).length), g w = (P i)[m]'hm ∧
          (m + 1 = j.1 + 1 ∨ j.1 + 2 = m) := by
      intro w hw
      cases w with
      | none =>
        have hj0 : j.1 = 0 := (spiderGraph_adj_some_none ℓ ⟨i, j⟩).mp hw
        exact ⟨0, by rw [hlen i]; omega, (h0 i).symm, .inl (by omega)⟩
      | some q =>
        rcases q with ⟨i', j'⟩
        have hadj := (spiderGraph_adj_some_some ℓ ⟨i, j⟩ ⟨i', j'⟩).mp hw
        dsimp only at hadj
        rcases hadj with ⟨rfl, hstep⟩
        exact ⟨j'.1 + 1, by rw [hlen i]; omega, rfl, by omega⟩
    obtain ⟨m₁, hm₁, hgw₁, hstep₁⟩ := hpos_spec w₁ h₁
    obtain ⟨m₂, hm₂, hgw₂, hstep₂⟩ := hpos_spec w₂ h₂
    have hmid : g (some ⟨i, j⟩) = (P i)[j.1 + 1]'(by rw [hlen i]; omega) := rfl
    rcases hstep₁ with hs₁ | hs₁ <;> rcases hstep₂ with hs₂ | hs₂
    · exact hg_inj (hgw₁.trans ((by congr 1; omega : (P i)[m₁]'hm₁ = (P i)[m₂]'hm₂).trans
        hgw₂.symm))
    · exfalso
      have hlen2 : j.1 + 2 < (P i).length := by omega
      have h1' : (P i)[j.1]'(by omega) ≠ (P i)[j.1 + 1]'(by omega) :=
        (hP i).adj_getElem (i := j.1) (by omega)
      have h2' : (P i)[j.1 + 1]'(by omega) ≠ (P i)[j.1 + 2]'hlen2 :=
        (hP i).adj_getElem (i := j.1 + 1) hlen2
      have hc' : C.get (g (some ⟨i, j⟩)) (g w₁) (hg_inj.ne h₁.ne) =
          C.get (g (some ⟨i, j⟩)) (g w₂) (hg_inj.ne h₂.ne) := hcol
      have e1 : C.get ((P i)[j.1]'(by omega)) ((P i)[j.1 + 1]'(by omega)) h1' =
          C.get (g (some ⟨i, j⟩)) (g w₁) (hg_inj.ne h₁.ne) := by
        rw [top_get_symm C h1']
        exact top_get_congr hmid.symm (by rw [hgw₁]; congr 1; omega) h1'.symm (hg_inj.ne h₁.ne)
      have e2 : C.get (g (some ⟨i, j⟩)) (g w₂) (hg_inj.ne h₂.ne) =
          C.get ((P i)[j.1 + 1]'(by omega)) ((P i)[j.1 + 2]'hlen2) h2' :=
        top_get_congr hmid (by rw [hgw₂]; congr 1; omega) (hg_inj.ne h₂.ne) h2'
      exact (hP i).top_color_ne hlen2 h1' h2' (e1.trans (hc'.trans e2))
    · exfalso
      have hlen2 : j.1 + 2 < (P i).length := by omega
      have h1' : (P i)[j.1]'(by omega) ≠ (P i)[j.1 + 1]'(by omega) :=
        (hP i).adj_getElem (i := j.1) (by omega)
      have h2' : (P i)[j.1 + 1]'(by omega) ≠ (P i)[j.1 + 2]'hlen2 :=
        (hP i).adj_getElem (i := j.1 + 1) hlen2
      have hc' : C.get (g (some ⟨i, j⟩)) (g w₂) (hg_inj.ne h₂.ne) =
          C.get (g (some ⟨i, j⟩)) (g w₁) (hg_inj.ne h₁.ne) := hcol.symm
      have e1 : C.get ((P i)[j.1]'(by omega)) ((P i)[j.1 + 1]'(by omega)) h1' =
          C.get (g (some ⟨i, j⟩)) (g w₂) (hg_inj.ne h₂.ne) := by
        rw [top_get_symm C h1']
        exact top_get_congr hmid.symm (by rw [hgw₂]; congr 1; omega) h1'.symm (hg_inj.ne h₂.ne)
      have e2 : C.get (g (some ⟨i, j⟩)) (g w₁) (hg_inj.ne h₁.ne) =
          C.get ((P i)[j.1 + 1]'(by omega)) ((P i)[j.1 + 2]'hlen2) h2' :=
        top_get_congr hmid (by rw [hgw₁]; congr 1; omega) (hg_inj.ne h₁.ne) h2'
      exact (hP i).top_color_ne hlen2 h1' h2' (e1.trans (hc'.trans e2))
    · exact hg_inj (hgw₁.trans ((by congr 1; omega : (P i)[m₁]'hm₁ = (P i)[m₂]'hm₂).trans
        hgw₂.symm))

/-- **Claim**: if a mono-$C_3$-free edge-colored `K_V` contains a nice
octopus $O^*_{\ell_2,\dots,\ell_k}$ with `∑ ℓ_i + 1 = |V|`, then it contains a properly colored
spanning spider with leg lengths `ℓ₁, …, ℓ_k` (`2 ≤ ℓ₁` holds automatically since the octopus
contains `3 + ∑_{i=2}^k ℓ_i` vertices). -/
theorem claim_octopus [Fintype V] {k : ℕ} (hk : 1 ≤ k) {ℓ : Fin k → ℕ}
    (hℓ_pos : ∀ i, 1 ≤ ℓ i)
    (hsum : (∑ i : Fin k, ℓ i) + 1 = Fintype.card V)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {u x y : V} {legs : Fin (k - 1) → List V}
    (hO : IsNiceOctopus C u x y legs (fun i : Fin (k - 1) ↦ ℓ ⟨i.1 + 1, by omega⟩)) :
    HasProperlyColoredCopy C (SpiderGraph ℓ) := by
  classical
  rw [isNiceOctopus_def] at hO
  rcases hO with ⟨hce, hlenL, hheadL, hshov, hxy_not, hdisjL, hfirstL⟩
  have hcons : ∀ i : Fin (k - 1), legs i = u :: (legs i).tail := fun i ↦ by
    cases hli : legs i with
    | nil => have hh := hheadL i; rw [hli] at hh; simp at hh
    | cons a as =>
      have ha : a = u := Option.some.inj (by simpa [hli] using hheadL i)
      subst ha; rfl
  have htail_len : ∀ i : Fin (k - 1), (legs i).tail.length = ℓ ⟨i.1 + 1, by omega⟩ := fun i ↦ by
    have h1 := hlenL i; rw [hcons i, List.length_cons] at h1; omega
  have htail_nd : ∀ i : Fin (k - 1), (legs i).tail.Nodup := fun i ↦
    (List.nodup_cons.mp (hshov i).isPCPathList.nodup).2
  have hu_not_tail : ∀ i : Fin (k - 1), u ∉ (legs i).tail := fun i ↦
    (List.nodup_cons.mp (hshov i).isPCPathList.nodup).1
  have htail_disj : Pairwise fun i j : Fin (k - 1) ↦
      Disjoint (legs i).tail.toFinset (legs j).tail.toFinset := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hzi hzj
    have h1 : z ∈ legs i := by rw [hcons i]; exact List.mem_cons_of_mem u (List.mem_toFinset.mp hzi)
    have h2 : z ∈ legs j := by rw [hcons j]; exact List.mem_cons_of_mem u (List.mem_toFinset.mp hzj)
    exact hu_not_tail i (hdisjL i j hij z h1 h2 ▸ List.mem_toFinset.mp hzi)
  let tailU : Finset V := Finset.univ.biUnion fun i : Fin (k - 1) ↦ (legs i).tail.toFinset
  have htailU_card : tailU.card = ∑ i : Fin (k - 1), ℓ ⟨i.1 + 1, by omega⟩ := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ htail_disj hij)]
    exact Finset.sum_congr rfl fun i _ ↦
      (List.toFinset_card_of_nodup (htail_nd i)).trans (htail_len i)
  let tri : Finset V := {u, x, y}
  have hdce := hce.distinct
  have htri_card : tri.card = 3 := by
    have hu_not : u ∉ ({x, y} : Finset V) := by simp [hdce.2.1.symm, hdce.2.2.symm]
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hdce.1]
  have htri_disj : Disjoint tri tailU := by
    rw [Finset.disjoint_left]
    intro z hzt hzu
    obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.mp hzu
    have hzi' : z ∈ (legs i).tail := List.mem_toFinset.mp hzi
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hzt
    rcases hzt with rfl | rfl | rfl
    · exact hu_not_tail i hzi'
    · exact (hxy_not i).1 (by rw [hcons i]; exact List.mem_cons_of_mem u hzi')
    · exact (hxy_not i).2 (by rw [hcons i]; exact List.mem_cons_of_mem u hzi')
  let used : Finset V := tri ∪ tailU
  have hused_card : used.card = 3 + ∑ i : Fin (k - 1), ℓ ⟨i.1 + 1, by omega⟩ := by
    rw [Finset.card_union_of_disjoint htri_disj, htri_card, htailU_card]
  have hsum_split : ∑ i : Fin k, ℓ i =
      ℓ ⟨0, by omega⟩ + ∑ i : Fin (k - 1), ℓ ⟨i.1 + 1, by omega⟩ := by
    let e : Fin k ≃ Fin ((k - 1) + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    congr 1
  have hused_le : used.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ used
  have hℓ0 : 2 ≤ ℓ ⟨0, by omega⟩ := by omega
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = ℓ ⟨0, by omega⟩ - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hused_card]
    omega
  have hF_disj : u ∉ F ∧ x ∉ F ∧ y ∉ F := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_left _ (by simp [tri]))
  obtain ⟨P₀, hP₀, hP₀_head, hP₀_len, hP₀_mem, hP₀_col⟩ :=
    lem_merge_triangle_finset hC hce hF_disj
  have hP₀_len' : P₀.length = ℓ ⟨0, by omega⟩ + 1 := by omega
  let P : Fin k → List V := fun i ↦ if hi : i.1 = 0 then P₀ else legs ⟨i.1 - 1, by omega⟩
  refine hasProperlyColoredCopy_spiderGraph_of_legs hℓ_pos (v₀ := u) (P := P) ?_ ?_ ?_ ?_ ?_
  · intro i
    by_cases hi : i.1 = 0
    · simp only [P, hi, ↓reduceDIte]; exact hP₀
    · simp only [P, hi, ↓reduceDIte]
      rw [hcons ⟨i.1 - 1, by omega⟩]; exact (hshov ⟨i.1 - 1, by omega⟩).isPCPathList
  · intro i
    by_cases hi : i.1 = 0
    · simp only [P, hi, ↓reduceDIte]; exact hP₀_head
    · simp only [P, hi, ↓reduceDIte]; exact hheadL ⟨i.1 - 1, by omega⟩
  · intro i
    by_cases hi : i.1 = 0
    · simp only [P, hi, ↓reduceDIte, hP₀_len']
      have : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [this]
    · simp only [P, hi, ↓reduceDIte, hlenL]
      have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
  · intro i j hij z hzi hzj
    have hP0_leg : ∀ (m : Fin (k - 1)), z ∈ P₀ → z ∈ legs m → z = u := by
      intro m hz0 hzm
      rw [hcons m, List.mem_cons] at hzm
      rcases hzm with rfl | hzt
      · rfl
      · exfalso
        have hzu : z ∈ used := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, List.mem_toFinset.mpr hzt⟩)
        rcases (hP₀_mem z).mp hz0 with rfl | rfl | rfl | hzF
        · exact hu_not_tail m hzt
        · exact (hxy_not m).1 (by rw [hcons m]; exact List.mem_cons_of_mem u hzt)
        · exact (hxy_not m).2 (by rw [hcons m]; exact List.mem_cons_of_mem u hzt)
        · exact (Finset.mem_sdiff.mp hzF).2 hzu
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact (hij (Fin.ext (hi.trans hj.symm))).elim
    · simp only [P, hi, hj, ↓reduceDIte] at hzi hzj
      exact hP0_leg ⟨j.1 - 1, by omega⟩ hzi hzj
    · simp only [P, hi, hj, ↓reduceDIte] at hzi hzj
      exact hP0_leg ⟨i.1 - 1, by omega⟩ hzj hzi
    · simp only [P, hi, hj, ↓reduceDIte] at hzi hzj
      exact hdisjL ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        (fun heq ↦ hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) z hzi hzj
  · intro i j hij h₁ h₂
    have hP0_vs_leg : ∀ (m : Fin (k - 1)) (h10 : 1 < P₀.length) (h01 : u ≠ P₀[1]'h10)
        (h2m : 1 < (legs m).length) (h0m : u ≠ (legs m)[1]'h2m),
        C.get u (P₀[1]'h10) h01 ≠ C.get u ((legs m)[1]'h2m) h0m := by
      intro m h10 h01 h2m h0m
      have hm_tail : (legs m).tail ≠ [] := fun hnil ↦ by
        have hlen1 := htail_len m; rw [hnil, List.length_nil] at hlen1
        have := hℓ_pos ⟨m.1 + 1, by omega⟩; omega
      cases ht : (legs m).tail with
      | nil => exact (hm_tail ht).elim
      | cons w₂ rest' =>
        have hlm : legs m = u :: w₂ :: rest' := by rw [hcons m, ht]
        have heq_w : (legs m)[1]'h2m = w₂ := by simp [hlm]
        have hw₂_ne : u ≠ w₂ := heq_w ▸ h0m
        have hsh : NiceShovel C u (w₂ :: rest') x y := ht ▸ hshov m
        have hne_x := hsh.first_ne_left hw₂_ne hdce.2.1.symm
        have hne_y := hsh.first_ne_right hw₂_ne hdce.2.2.symm
        rcases hP₀_col h10 h01 hdce.2.1.symm hdce.2.2.symm with hc | hc
        · intro heq; exact hne_x ((top_get_congr rfl heq_w.symm hw₂_ne h0m).trans
            (heq.symm.trans hc))
        · intro heq; exact hne_y ((top_get_congr rfl heq_w.symm hw₂_ne h0m).trans
            (heq.symm.trans hc))
    have hleg_ge2 : ∀ (t : Fin k) (ht : t.1 ≠ 0), 2 ≤ (legs ⟨t.1 - 1, by omega⟩).length := by
      intro t ht
      rw [hlenL]
      have hidx : (⟨t.1 - 1 + 1, by omega⟩ : Fin k) = t := Fin.ext (by dsimp; omega)
      rw [hidx]; have := hℓ_pos t; omega
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact (hij (Fin.ext (hi.trans hj.symm))).elim
    · simp only [P, hi, hj, ↓reduceDIte] at h₁ h₂ ⊢
      exact hP0_vs_leg ⟨j.1 - 1, by omega⟩ (by omega) h₁ (by have := hleg_ge2 j hj; omega) h₂
    · simp only [P, hi, hj, ↓reduceDIte] at h₁ h₂ ⊢
      exact (hP0_vs_leg ⟨i.1 - 1, by omega⟩ (by omega) h₂
        (by have := hleg_ge2 i hi; omega) h₁).symm
    · simp only [P, hi, hj, ↓reduceDIte] at h₁ h₂ ⊢
      exact hfirstL ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (hleg_ge2 i hi) (hleg_ge2 j hj)
        (fun heq ↦ hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))) h₁ h₂

end SpiderAssemblyAndOctopus

section BowtieClaims

variable {V K : Type*}

private lemma monoColorDegree_eq_card_filter [Fintype V] (C : TopEdgeLabeling V K)
    (v : V) (c : K) [DecidablePred (fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c)] :
    monoColorDegree C v c =
      (Finset.univ.filter fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c).card := by
  rw [monoColorDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext u; simp

/-- **Claim**: in a mono-$C_3$-free complete graph with no nice bowtie,
at most one color appears at least twice at any vertex `v`. -/
theorem claim_color_once [Finite V] {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    (hno : ∀ (S : Finset V) (c : V), ¬ IsNiceBowtieAt C S c)
    (v : V) {c₁ c₂ : K}
    (h1 : 2 ≤ monoColorDegree C v c₁) (h2 : 2 ≤ monoColorDegree C v c₂) :
    c₁ = c₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hc
  let S₁ : Finset V := Finset.univ.filter fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c₁
  let S₂ : Finset V := Finset.univ.filter fun u : V ↦ ∃ h : v ≠ u, C.get v u h = c₂
  have hS₁ : 1 < S₁.card := by rw [← monoColorDegree_eq_card_filter C v c₁]; omega
  have hS₂ : 1 < S₂.card := by rw [← monoColorDegree_eq_card_filter C v c₂]; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp hS₁
  obtain ⟨u₃, hu₃, u₄, hu₄, h34⟩ := Finset.one_lt_card.mp hS₂
  obtain ⟨hv1, hc1⟩ := (Finset.mem_filter.mp hu₁).2
  obtain ⟨hv2, hc2⟩ := (Finset.mem_filter.mp hu₂).2
  obtain ⟨hv3, hc3⟩ := (Finset.mem_filter.mp hu₃).2
  obtain ⟨hv4, hc4⟩ := (Finset.mem_filter.mp hu₄).2
  have h13 : u₁ ≠ u₃ := fun h ↦ hc (hc1.symm.trans ((top_get_congr rfl h hv1 hv3).trans hc3))
  have h14 : u₁ ≠ u₄ := fun h ↦ hc (hc1.symm.trans ((top_get_congr rfl h hv1 hv4).trans hc4))
  have h23 : u₂ ≠ u₃ := fun h ↦ hc (hc2.symm.trans ((top_get_congr rfl h hv2 hv3).trans hc3))
  have h24 : u₂ ≠ u₄ := fun h ↦ hc (hc2.symm.trans ((top_get_congr rfl h hv2 hv4).trans hc4))
  have hshort : NiceShortBowtie C v u₁ u₂ u₃ u₄ := by
    refine niceShortBowtie_iff.mpr ⟨by simp [hv1, hv2, hv3, hv4, h12, h13, h14, h23, h24, h34],
      centerEdge_of_monoTriangleFree hC hv1 hv2 h12 (hc1.trans hc2.symm),
      centerEdge_of_monoTriangleFree hC hv3 hv4 h34 (hc3.trans hc4.symm),
      hv1, hv2, hv3, hv4, ?_, ?_, ?_, ?_⟩
    · rw [hc1, hc3]; exact hc
    · rw [hc1, hc4]; exact hc
    · rw [hc2, hc3]; exact hc
    · rw [hc2, hc4]; exact hc
  exact hno {v, u₁, u₂, u₃, u₄} v (isNiceBowtieAt_iff.mpr
    ⟨by simp, .inl ⟨u₁, u₂, u₃, u₄, fun z ↦ by simp, hshort⟩⟩)

/-- **Claim**: if `C` is mono-$C_3$-free and nice-bowtie-free, and
every vertex `u` has monochromatic degree at least `4` in color `f u`, then every edge `u v` has
color `f u` or `f v`. -/
theorem claim_degenerate [Finite V] {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    (hno : ∀ (S : Finset V) (c : V), ¬ IsNiceBowtieAt C S c)
    (f : V → K) (hf : ∀ u : V, 4 ≤ monoColorDegree C u (f u))
    {u v : V} (huv : u ≠ v) :
    C.get u v huv = f u ∨ C.get u v huv = f v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hneither
  push Not at hneither
  obtain ⟨hnu, hnv⟩ := hneither
  let Su : Finset V := Finset.univ.filter fun w : V ↦ ∃ h : u ≠ w, C.get u w h = f u
  let Sv : Finset V := Finset.univ.filter fun w : V ↦ ∃ h : v ≠ w, C.get v w h = f v
  have hSu : 4 ≤ Su.card := by rw [← monoColorDegree_eq_card_filter C u (f u)]; exact hf u
  have hSv : 4 ≤ Sv.card := by rw [← monoColorDegree_eq_card_filter C v (f v)]; exact hf v
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < Su.card)
  obtain ⟨huu₁, hcu₁⟩ := (Finset.mem_filter.mp hu₁).2
  obtain ⟨huu₂, hcu₂⟩ := (Finset.mem_filter.mp hu₂).2
  have hu₁v : u₁ ≠ v := fun h ↦ hnu ((top_get_congr rfl h.symm huv huu₁).trans hcu₁)
  have hu₂v : u₂ ≠ v := fun h ↦ hnu ((top_get_congr rfl h.symm huv huu₂).trans hcu₂)
  have hSv' : 1 < (Sv \ {u₁, u₂}).card := by
    have h1 := Finset.le_card_sdiff ({u₁, u₂} : Finset V) Sv
    have h2 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp hSv'
  obtain ⟨hv₁S, hv₁_not⟩ := Finset.mem_sdiff.mp hv₁
  obtain ⟨hv₂S, hv₂_not⟩ := Finset.mem_sdiff.mp hv₂
  obtain ⟨hvv₁, hcv₁⟩ := (Finset.mem_filter.mp hv₁S).2
  obtain ⟨hvv₂, hcv₂⟩ := (Finset.mem_filter.mp hv₂S).2
  have hv₁u : v₁ ≠ u := fun h ↦
    hnv ((top_get_symm C huv).trans ((top_get_congr rfl h.symm huv.symm hvv₁).trans hcv₁))
  have hv₂u : v₂ ≠ u := fun h ↦
    hnv ((top_get_symm C huv).trans ((top_get_congr rfl h.symm huv.symm hvv₂).trans hcv₂))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₁_not hv₂_not
  have hsh_v : NiceShovel C v [u] v₁ v₂ := by
    refine niceShovel_iff.mpr ⟨isPCPathList_pair C huv.symm,
      by simp [hvv₁.symm, hv₁u], by simp [hvv₂.symm, hv₂u],
      centerEdge_of_monoTriangleFree hC hvv₁ hvv₂ hv12 (hcv₁.trans hcv₂.symm),
      fun w₂ rest' hrest hvu' hvv₁' hvv₂' ↦ ?_⟩
    simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
    refine ⟨?_, ?_⟩
    · rw [top_get_symm C huv.symm, hcv₁]; exact hnv
    · rw [top_get_symm C huv.symm, hcv₂]; exact hnv
  have hsh_u : NiceShovel C u [v] u₁ u₂ := by
    refine niceShovel_iff.mpr ⟨isPCPathList_pair C huv,
      by simp [huu₁.symm, hu₁v], by simp [huu₂.symm, hu₂v],
      centerEdge_of_monoTriangleFree hC huu₁ huu₂ hu12 (hcu₁.trans hcu₂.symm),
      fun w₂ rest' hrest huv' huu₁' huu₂' ↦ ?_⟩
    simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
    refine ⟨?_, ?_⟩
    · rw [hcu₁]; exact hnu
    · rw [hcu₂]; exact hnu
  have hnd : ([u₁, u₂, u, v, v₁, v₂] : List V).Nodup := by
    simp [hu12, huu₁.symm, hu₁v, Ne.symm hv₁_not.1, Ne.symm hv₂_not.1,
      huu₂.symm, hu₂v, Ne.symm hv₁_not.2, Ne.symm hv₂_not.2,
      huv, hv₁u.symm, hv₂u.symm, hvv₁, hvv₂, hv12]
  have hlong : NiceLongBowtie C u₁ u₂ u v v₁ v₂ :=
    niceLongBowtie_iff.mpr ⟨hnd, hsh_v, hsh_u⟩
  exact hno {u₁, u₂, u, v, v₁, v₂} u (isNiceBowtieAt_iff.mpr
    ⟨by simp, .inr ⟨u₁, u₂, v, v₁, v₂, fun z ↦ by simp, hlong⟩⟩)

/-- Existence of a maximal collection of pairwise vertex-disjoint nice bowties in any finite
edge-colored complete graph. -/
theorem exists_maximal_disjoint_bowties [Finite V] (C : TopEdgeLabeling V K) :
    ∃ (s : ℕ) (B : Fin s → Finset V) (c : Fin s → V),
      (∀ i, IsNiceBowtieAt C (B i) (c i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ (S : Finset V) (v : V), (∀ i, Disjoint S (B i)) → ¬ IsNiceBowtieAt C S v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let P : ℕ → Prop := fun s ↦ ∃ (B : Fin s → Finset V) (c : Fin s → V),
    (∀ i, IsNiceBowtieAt C (B i) (c i)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hP_le : ∀ s, P s → s ≤ Fintype.card V := by
    rintro s ⟨B, c, hB, hdisj⟩
    have hc_inj : Function.Injective c := by
      intro i j hij
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj i j hne))
        (isNiceBowtieAt_iff.mp (hB i)).1 (hij ▸ (isNiceBowtieAt_iff.mp (hB j)).1)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective c hc_inj
  let valid : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hvalid_ne : valid.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩⟩
  let s := valid.max' hvalid_ne
  have hs_mem : s ∈ valid := Finset.max'_mem valid hvalid_ne
  obtain ⟨B, c, hB, hdisj⟩ := (Finset.mem_filter.mp hs_mem).2
  refine ⟨s, B, c, hB, hdisj, fun S v hS_disj hSv ↦ ?_⟩
  have hP_succ : P (s + 1) := by
    let B' : Fin (s + 1) → Finset V := fun i ↦ if hi : i.1 < s then B ⟨i.1, hi⟩ else S
    let c' : Fin (s + 1) → V := fun i ↦ if hi : i.1 < s then c ⟨i.1, hi⟩ else v
    refine ⟨B', c', fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_cases hi : i.1 < s
      · simp only [B', c', hi, ↓reduceDIte]; exact hB ⟨i.1, hi⟩
      · simp only [B', c', hi, ↓reduceDIte]; exact hSv
    · by_cases hi : i.1 < s <;> by_cases hj : j.1 < s
      · simp only [B', hi, hj, ↓reduceDIte]
        exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩
          (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)))
      · simp only [B', hi, hj, ↓reduceDIte]; exact (hS_disj ⟨i.1, hi⟩).symm
      · simp only [B', hi, hj, ↓reduceDIte]; exact hS_disj ⟨j.1, hj⟩
      · exact (hij (Fin.ext (by omega))).elim
  have hs1_le : s + 1 ≤ Fintype.card V := hP_le (s + 1) hP_succ
  have hs1_mem : s + 1 ∈ valid :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP_succ⟩
  have hle_max : s + 1 ≤ s := Finset.le_max' valid (s + 1) hs1_mem
  omega

end BowtieClaims

section CaseOne

variable {V K : Type*}

private lemma not_mem_pair {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) : a ∉ [b, c] := by
  simp [h1, h2]

private lemma not_mem_triple {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) :
    a ∉ [b, c, d] := by
  simp [h1, h2, h3]

private lemma extract_shovel_from_bowtie {C : TopEdgeLabeling V K} {S : Finset V} {v v₀ : V}
    (hB : IsNiceBowtieAt C S v) (hv₀ : v₀ ∉ S) :
    ∃ (w a b : V) (rest : List V),
      NiceShovel C w rest a b ∧ a ∈ S ∧ b ∈ S ∧
        ((w = v ∧ rest = [v₀]) ∨ (w ≠ v ∧ w ∈ S ∧ rest = [v, v₀])) := by
  have hv₀v : v₀ ≠ v := fun h ↦ hv₀ (h ▸ (isNiceBowtieAt_iff.mp hB).1)
  rcases (isNiceBowtieAt_iff.mp hB).2 with
    ⟨u₁, u₂, u₃, u₄, hmem, hshort⟩ | ⟨v₁, v₂, v₄, v₅, v₆, hmem, hlong⟩
  · rcases niceShortBowtie_iff.mp hshort with
      ⟨hnd, hce1, hce2, h01, h02, h03, h04, c13, c14, c23, c24⟩
    have hu₁S : u₁ ∈ S := (hmem u₁).mpr (by simp)
    have hu₂S : u₂ ∈ S := (hmem u₂).mpr (by simp)
    have hu₃S : u₃ ∈ S := (hmem u₃).mpr (by simp)
    have hu₄S : u₄ ∈ S := (hmem u₄).mpr (by simp)
    by_cases h1 : C.get v v₀ hv₀v.symm ≠ C.get v u₁ h01 ∧ C.get v v₀ hv₀v.symm ≠ C.get v u₂ h02
    · refine ⟨v, u₁, u₂, [v₀], niceShovel_iff.mpr ⟨isPCPathList_pair C hv₀v.symm,
        not_mem_pair h01.ne.symm (fun h ↦ hv₀ (h ▸ hu₁S)),
        not_mem_pair h02.ne.symm (fun h ↦ hv₀ (h ▸ hu₂S)), hce1,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩, hu₁S, hu₂S, .inl ⟨rfl, rfl⟩⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest; exact h1
    · have h2 : C.get v v₀ hv₀v.symm ≠ C.get v u₃ h03 ∧ C.get v v₀ hv₀v.symm ≠ C.get v u₄ h04 := by
        have hor : C.get v v₀ hv₀v.symm = C.get v u₁ h01 ∨
            C.get v v₀ hv₀v.symm = C.get v u₂ h02 := by
          by_contra h; push Not at h; exact h1 h
        rcases hor with heq | heq
        · exact ⟨fun h ↦ c13 (heq.symm.trans h), fun h ↦ c14 (heq.symm.trans h)⟩
        · exact ⟨fun h ↦ c23 (heq.symm.trans h), fun h ↦ c24 (heq.symm.trans h)⟩
      refine ⟨v, u₃, u₄, [v₀], niceShovel_iff.mpr ⟨isPCPathList_pair C hv₀v.symm,
        not_mem_pair h03.ne.symm (fun h ↦ hv₀ (h ▸ hu₃S)),
        not_mem_pair h04.ne.symm (fun h ↦ hv₀ (h ▸ hu₄S)), hce2,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩, hu₃S, hu₄S, .inl ⟨rfl, rfl⟩⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest; exact h2
  · rcases niceLongBowtie_iff.mp hlong with ⟨hnd, hsh4, hsh3⟩
    have hv₁S : v₁ ∈ S := (hmem v₁).mpr (by simp)
    have hv₂S : v₂ ∈ S := (hmem v₂).mpr (by simp)
    have hv₄S : v₄ ∈ S := (hmem v₄).mpr (by simp)
    have hv₅S : v₅ ∈ S := (hmem v₅).mpr (by simp)
    have hv₆S : v₆ ∈ S := (hmem v₆).mpr (by simp)
    have hd3 := hsh3.distinct
    have hd4 := hsh4.distinct
    have hvv₄ : v ≠ v₄ := hsh3.isPCPathList.adj_getElem (i := 0) (by simp)
    by_cases h1 : C.get v v₀ hv₀v.symm ≠ C.get v v₁ hd3.2.2.2.1.symm ∧
        C.get v v₀ hv₀v.symm ≠ C.get v v₂ hd3.2.2.2.2.symm
    · refine ⟨v, v₁, v₂, [v₀], niceShovel_iff.mpr ⟨isPCPathList_pair C hv₀v.symm,
        not_mem_pair hd3.2.2.2.1 (fun h ↦ hv₀ (h ▸ hv₁S)),
        not_mem_pair hd3.2.2.2.2 (fun h ↦ hv₀ (h ▸ hv₂S)), hsh3.centerEdge,
        fun w₂ rest' hrest _ _ _ ↦ ?_⟩, hv₁S, hv₂S, .inl ⟨rfl, rfl⟩⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest; exact h1
    · have hcol_ne : C.get v₄ v hvv₄.symm ≠ C.get v v₀ hv₀v.symm := by
        have hor : C.get v v₀ hv₀v.symm = C.get v v₁ hd3.2.2.2.1.symm ∨
            C.get v v₀ hv₀v.symm = C.get v v₂ hd3.2.2.2.2.symm := by
          by_contra h; push Not at h; exact h1 h
        intro heq
        have heq' : C.get v v₄ hvv₄ = C.get v v₀ hv₀v.symm :=
          (top_get_symm C hvv₄).trans heq
        rcases hor with hc | hc
        · exact hsh3.first_ne_left hvv₄ hd3.2.2.2.1.symm (heq'.trans hc)
        · exact hsh3.first_ne_right hvv₄ hd3.2.2.2.2.symm (heq'.trans hc)
      have hv₄v₀ : v₄ ≠ v₀ := fun h ↦ hv₀ (h ▸ hv₄S)
      have hpc3 : IsPCPathList C [v₄, v, v₀] :=
        (isPCPathList_pair C hv₀v.symm).cons_top (by simp [hvv₄.symm, hv₄v₀])
          fun _ _ _ ↦ hcol_ne
      refine ⟨v₄, v₅, v₆, [v, v₀], niceShovel_iff.mpr ⟨hpc3,
        not_mem_triple hd4.2.2.2.1 (fun h ↦ hd4.2.1 (by simp [h])) (fun h ↦ hv₀ (h ▸ hv₅S)),
        not_mem_triple hd4.2.2.2.2 (fun h ↦ hd4.2.2.1 (by simp [h])) (fun h ↦ hv₀ (h ▸ hv₆S)),
        hsh4.centerEdge, fun w₂ rest' hrest _ _ _ ↦ ?_⟩, hv₅S, hv₆S, .inr ⟨hvv₄.symm, hv₄S, rfl⟩⟩
      simp only [List.cons.injEq] at hrest; obtain ⟨rfl, rfl⟩ := hrest
      exact ⟨hsh4.first_ne_left hvv₄.symm hd4.2.2.2.1.symm,
        hsh4.first_ne_right hvv₄.symm hd4.2.2.2.2.symm⟩

private lemma isPCPathList_of_niceShovel_ext {C : TopEdgeLabeling V K}
    {w a b : V} {rest : List V} (hY : NiceShovel C w rest a b) :
    IsPCPathList C (rest.reverse ++ [w, a, b]) := by
  have hd := hY.distinct
  have h1 : IsPCPathList C (a :: w :: rest) := by
    refine hY.isPCPathList.cons_of_get hd.2.1 fun w₂ rest' hrest haw hww₂ heq ↦ ?_
    subst hrest
    exact hY.first_ne_left hww₂ haw.symm (heq.symm.trans (top_get_symm C haw))
  have h2 : IsPCPathList C (b :: a :: w :: rest) := by
    refine h1.cons_top (by simp [hd.1.symm, hd.2.2.1]) fun _ _ _ heq ↦ ?_
    exact hY.centerEdge.top_ne_left hd.1 hd.2.2.2.1.symm
      ((top_get_symm C hd.1).trans (heq.trans (top_get_symm C hd.2.2.2.1)))
  simpa [List.append_assoc] using h2.reverse

/-- **Theorem 2, Case 1** (`main-submit.tex:412-421`): if a mono-$C_3$-free edge-colored `K_V`
contains at least `g(S_k, C_3) + 1` pairwise vertex-disjoint nice bowties, then it contains a
properly colored spanning spider with leg lengths `ℓ`. -/
theorem thm_k_spider_case1 [Fintype V] {k : ℕ} {ℓ : Fin k → ℕ}
    (hℓ_pos : ∀ i, 1 ≤ ℓ i) (hsum : (∑ i : Fin k, ℓ i) + 1 = Fintype.card V)
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    {s : ℕ} (hs : constraintRamseyStarTriangle k + 1 ≤ s)
    (B : Fin s → Finset V) (c : Fin s → V)
    (hB : ∀ i, IsNiceBowtieAt C (B i) (c i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    HasProperlyColoredCopy C (SpiderGraph ℓ) := by
  classical
  have hc_inj : Function.Injective c := fun i j hij ↦ by
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj i j hne))
      (isNiceBowtieAt_iff.mp (hB i)).1 (hij ▸ (isNiceBowtieAt_iff.mp (hB j)).1)
  let emb : Fin s ↪ V := ⟨c, hc_inj⟩
  let CW : TopEdgeLabeling (Fin s) K := C.pullback emb
  have hCW : IsMonoTriangleFree CW :=
    hC.pullback ⟨⟨emb, fun h ↦ emb.injective.ne h⟩, emb.injective⟩
  obtain ⟨f, hf_rain⟩ := exists_rainbow_star_of_constraintRamsey_lt (k := k) CW hCW
    (by rw [Fintype.card_fin]; omega)
  let i₀ : Fin s := f 0
  let v₀ : V := c i₀
  let idx : Fin k → Fin s := fun j ↦ f j.succ
  let v : Fin k → V := fun j ↦ c (idx j)
  have hidx_ne0 : ∀ j : Fin k, idx j ≠ i₀ := fun j h ↦
    Fin.succ_ne_zero j (f.injective h)
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
    Fin.succ_inj.mp (f.injective h)
  have hv₀_not : ∀ j : Fin k, v₀ ∉ B (idx j) := fun j hmem ↦
    (Finset.disjoint_left.mp (hdisj i₀ (idx j) (hidx_ne0 j).symm))
      (isNiceBowtieAt_iff.mp (hB i₀)).1 hmem
  have hv_col_ne : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      ∀ (h₁ : v₀ ≠ v j₁) (h₂ : v₀ ≠ v j₂), C.get v₀ (v j₁) h₁ ≠ C.get v₀ (v j₂) h₂ := by
    intro j₁ j₂ hne h₁ h₂ heq
    have he₁ : (s(0, j₁.succ) : Sym2 (Fin (k + 1))) ∈ (starGraph (0 : Fin (k + 1))).edgeSet := by
      simp [starGraph_adj, (Fin.succ_ne_zero j₁).symm]
    have he₂ : (s(0, j₂.succ) : Sym2 (Fin (k + 1))) ∈ (starGraph (0 : Fin (k + 1))).edgeSet := by
      simp [starGraph_adj, (Fin.succ_ne_zero j₂).symm]
    have hne_e : (s(0, j₁.succ) : Sym2 (Fin (k + 1))) ≠ s(0, j₂.succ) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hne (Fin.succ_inj.mp h2)
      · exact (Fin.succ_ne_zero j₂) h1.symm
    exact Copy.isRainbow_iff_forall_ne.mp hf_rain he₁ he₂ hne_e heq
  have hex_shov : ∀ j : Fin k, ∃ (w a b : V) (rest : List V),
      NiceShovel C w rest a b ∧ a ∈ B (idx j) ∧ b ∈ B (idx j) ∧
        ((w = v j ∧ rest = [v₀]) ∨ (w ≠ v j ∧ w ∈ B (idx j) ∧ rest = [v j, v₀])) :=
    fun j ↦ extract_shovel_from_bowtie (hB (idx j)) (hv₀_not j)
  choose w a b rest hshov haB hbB hcase using hex_shov
  let base : Fin k → List V := fun j ↦ (rest j).reverse ++ [w j, a j, b j]
  have hbase_pc : ∀ j, IsPCPathList C (base j) := fun j ↦ isPCPathList_of_niceShovel_ext (hshov j)
  have hbase_len : ∀ j, (base j).length = (rest j).length + 3 := fun j ↦ by simp [base]
  have hbase_01 : ∀ j, (base j)[0]'(by rw [hbase_len j]; omega) = v₀ ∧
      (base j)[1]'(by rw [hbase_len j]; omega) = v j := fun j ↦ by
    rcases hcase j with ⟨hw, hr⟩ | ⟨_, _, hr⟩
    · simp [base, hw, hr]
    · simp [base, hr]
  have hY_sub : ∀ j, ∀ z ∈ base j, z = v₀ ∨ z ∈ B (idx j) := by
    intro j z hz
    rcases hcase j with ⟨hw, hr⟩ | ⟨_, hwB, hr⟩
    · simp only [base, hw, hr, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr (isNiceBowtieAt_iff.mp (hB (idx j))).1, .inr (haB j), .inr (hbB j)]
    · simp only [base, hr, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr (isNiceBowtieAt_iff.mp (hB (idx j))).1, .inr hwB,
        .inr (haB j), .inr (hbB j)]
  let baseSet : Fin k → Finset V := fun j ↦
    if ℓ j ≤ (rest j).length + 2 then ((base j).take (ℓ j + 1)).toFinset.erase v₀
    else (base j).toFinset.erase v₀
  have hbaseSet_sub : ∀ j, baseSet j ⊆ B (idx j) := fun j z hz ↦ by
    by_cases hle : ℓ j ≤ (rest j).length + 2
    · simp only [baseSet, hle, ↓reduceIte, Finset.mem_erase, List.mem_toFinset] at hz
      exact (hY_sub j z (List.mem_of_mem_take hz.2)).resolve_left hz.1
    · simp only [baseSet, hle, ↓reduceIte, Finset.mem_erase, List.mem_toFinset] at hz
      exact (hY_sub j z hz.2).resolve_left hz.1
  have hbaseSet_card : ∀ j, (baseSet j).card = min (ℓ j) ((rest j).length + 2) := fun j ↦ by
    have hv₀_in_base : v₀ ∈ base j := (hbase_01 j).1 ▸ List.getElem_mem _
    by_cases hle : ℓ j ≤ (rest j).length + 2
    · have hv₀_in_take : v₀ ∈ (base j).take (ℓ j + 1) := by
        have hlen_t : ((base j).take (ℓ j + 1)).length = ℓ j + 1 := by
          rw [List.length_take, hbase_len j]; omega
        have h0t : ((base j).take (ℓ j + 1))[0]'(by omega) = v₀ := by
          rw [List.getElem_take]; exact (hbase_01 j).1
        exact h0t ▸ List.getElem_mem _
      simp only [baseSet, hle, ↓reduceIte]
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv₀_in_take),
        List.toFinset_card_of_nodup ((hbase_pc j).nodup.sublist (List.take_sublist _ _)),
        List.length_take, hbase_len j]
      omega
    · simp only [baseSet, hle, ↓reduceIte]
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv₀_in_base),
        List.toFinset_card_of_nodup (hbase_pc j).nodup, hbase_len j]
      omega
  have hbaseSet_disj : Pairwise fun j₁ j₂ : Fin k ↦ Disjoint (baseSet j₁) (baseSet j₂) :=
    fun j₁ j₂ hne ↦
      (hdisj (idx j₁) (idx j₂) (hidx_inj.ne hne)).mono (hbaseSet_sub j₁) (hbaseSet_sub j₂)
  let comm : Finset V := insert v₀ (Finset.univ.biUnion baseSet)
  have hv₀_not_biU : v₀ ∉ Finset.univ.biUnion baseSet := fun h ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    exact hv₀_not j (hbaseSet_sub j hj)
  have hcomm_card : comm.card = 1 + ∑ j : Fin k, min (ℓ j) ((rest j).length + 2) := by
    rw [Finset.card_insert_of_notMem hv₀_not_biU,
      Finset.card_biUnion (fun a _ b _ hab ↦ hbaseSet_disj hab)]
    rw [Finset.sum_congr rfl fun j _ ↦ hbaseSet_card j]; omega
  let U : Finset V := Finset.univ \ comm
  let defic : Fin k → ℕ := fun j ↦ ℓ j - min (ℓ j) ((rest j).length + 2)
  have hdefic_sum : ∑ j : Fin k, defic j = U.card := by
    have hadd : ∑ j : Fin k, (defic j + min (ℓ j) ((rest j).length + 2)) = ∑ j : Fin k, ℓ j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (min_le_left _ _)
    rw [Finset.sum_add_distrib] at hadd
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ comm), Finset.card_univ, hcomm_card]
    omega
  have hdefic_le_U : ∑ j : Fin k, defic j ≤ U.toList.length := by
    rw [Finset.length_toList, hdefic_sum]
  let Uj : Fin k → Finset V := fun j ↦ (slicePart U.toList defic j).toFinset
  have hUj_card : ∀ j, (Uj j).card = defic j := fun j ↦ by
    rw [List.toFinset_card_of_nodup (slicePart_nodup (Finset.nodup_toList U) defic j),
      slicePart_length hdefic_le_U j]
  have hUj_sub : ∀ j, Uj j ⊆ U := fun j z hz ↦
    Finset.mem_toList.mp (slicePart_subset defic j z (List.mem_toFinset.mp hz))
  have hUj_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Uj j₁) (Uj j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun z h1 h2 ↦
      slicePart_disjoint (Finset.nodup_toList U) hdefic_le_U hne
        (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hleg_ex : ∀ j : Fin k, ∃ P : List V, IsPCPathList C P ∧ P.head? = some v₀ ∧
      P.length = ℓ j + 1 ∧
      (∀ z ∈ P, z = v₀ ∨ z ∈ baseSet j ∨ z ∈ Uj j) ∧
      ∀ h1 : 1 < P.length, P[1]'h1 = v j := by
    intro j
    by_cases hle : ℓ j ≤ (rest j).length + 2
    · let P := (base j).take (ℓ j + 1)
      have hPlen : P.length = ℓ j + 1 := by
        simp only [P, List.length_take, hbase_len j]; omega
      refine ⟨P, (hbase_pc j).take (by have := hℓ_pos j; omega), ?_, hPlen, fun z hz ↦ ?_,
        fun _ ↦ ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        exact congrArg some (by simp only [P, List.getElem_take]; exact (hbase_01 j).1)
      · by_cases hzv : z = v₀
        · exact .inl hzv
        · exact .inr (.inl (by simp [baseSet, hle, hzv, P, hz]))
      · simp only [P, List.getElem_take]; exact (hbase_01 j).2
    · have hgt : (rest j).length + 2 < ℓ j := by omega
      have htri_in_base : w j ∈ baseSet j ∧ a j ∈ baseSet j ∧ b j ∈ baseSet j := by
        have hv₀w : w j ≠ v₀ := fun h ↦ by
          rcases hcase j with ⟨hw, _⟩ | ⟨_, hwB, _⟩
          · exact hv₀_not j (h ▸ hw ▸ (isNiceBowtieAt_iff.mp (hB (idx j))).1)
          · exact hv₀_not j (h ▸ hwB)
        have hv₀a : a j ≠ v₀ := fun h ↦ hv₀_not j (h ▸ haB j)
        have hv₀b : b j ≠ v₀ := fun h ↦ hv₀_not j (h ▸ hbB j)
        refine ⟨?_, ?_, ?_⟩ <;> simp [baseSet, hle, base, hv₀w, hv₀a, hv₀b]
      have hdisj_tri : w j ∉ Uj j ∧ a j ∉ Uj j ∧ b j ∉ Uj j := by
        have hnotU : ∀ z ∈ baseSet j, z ∉ Uj j := fun z hz hzu ↦
          (Finset.mem_sdiff.mp (hUj_sub j hzu)).2
            (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩))
        exact ⟨hnotU _ htri_in_base.1, hnotU _ htri_in_base.2.1, hnotU _ htri_in_base.2.2⟩
      obtain ⟨Q, hQ, hQhead, hQlen, hQmem, hQcol⟩ :=
        lem_merge_triangle_finset hC (hshov j).centerEdge hdisj_tri
      have hQ0 : Q[0]'(by omega) = w j := hQ.getElem_zero_eq_of_head? hQhead
      have hQlen' : Q.length = 3 + defic j := by rw [hQlen, hUj_card j]
      have hQ_sub : ∀ z ∈ Q, z ∈ baseSet j ∨ z ∈ Uj j := fun z hz ↦ by
        rcases (hQmem z).mp hz with rfl | rfl | rfl | hzU
        exacts [.inl htri_in_base.1, .inl htri_in_base.2.1, .inl htri_in_base.2.2, .inr hzU]
      have hdY := (hshov j).distinct
      rcases hcase j with ⟨hw, hr⟩ | ⟨hwne, _, hr⟩
      · have hsh1 : NiceShovel C (v j) [v₀] (a j) (b j) := hw ▸ hr ▸ hshov j
        have hrl : (rest j).length = 1 := by rw [hr]; rfl
        have hv₀Q : v₀ ∉ Q := fun h ↦ by
          rcases hQ_sub v₀ h with hb | hu
          · exact hv₀_not j (hbaseSet_sub j hb)
          · exact (Finset.mem_sdiff.mp (hUj_sub j hu)).2 (Finset.mem_insert_self v₀ _)
        have hP : IsPCPathList C (v₀ :: Q) := by
          refine hQ.cons_top hv₀Q fun hQ2 hv₀q0 hq01 heq ↦ ?_
          have hwv₀ : v j ≠ v₀ := fun h ↦ hv₀_not j (h ▸ (isNiceBowtieAt_iff.mp (hB (idx j))).1)
          have hq1_ne : w j ≠ Q[1]'(by omega) := hQ0 ▸ hq01
          have hc1 : C.get (w j) (Q[1]'(by omega)) hq1_ne =
              C.get (w j) (a j) hdY.2.2.2.1.symm ∨
              C.get (w j) (Q[1]'(by omega)) hq1_ne =
              C.get (w j) (b j) hdY.2.2.2.2.symm := hQcol (by omega) hq1_ne _ _
          have heq' : C.get (w j) v₀ (hw ▸ hwv₀) = C.get (w j) (Q[1]'(by omega)) hq1_ne :=
            (top_get_congr hQ0.symm rfl _ hv₀q0.symm).trans
              ((top_get_symm C hv₀q0.symm).trans
                (heq.trans (top_get_congr hQ0 rfl hq01 hq1_ne)))
          have hne_a : C.get (w j) v₀ (hw ▸ hwv₀) ≠ C.get (w j) (a j) hdY.2.2.2.1.symm := by
            intro h
            have h1 := hsh1.first_ne_left hwv₀ (hw ▸ hdY.2.2.2.1.symm)
            exact h1 ((top_get_congr hw.symm rfl _ _).trans (h.trans (top_get_congr hw rfl _ _)))
          have hne_b : C.get (w j) v₀ (hw ▸ hwv₀) ≠ C.get (w j) (b j) hdY.2.2.2.2.symm := by
            intro h
            have h1 := hsh1.first_ne_right hwv₀ (hw ▸ hdY.2.2.2.2.symm)
            exact h1 ((top_get_congr hw.symm rfl _ _).trans (h.trans (top_get_congr hw rfl _ _)))
          exact hc1.elim (fun h ↦ hne_a (heq'.trans h)) (fun h ↦ hne_b (heq'.trans h))
        refine ⟨v₀ :: Q, hP, rfl, ?_, fun z hz ↦ ?_, fun _ ↦ by simpa [hw] using hQ0⟩
        · simp only [List.length_cons, hQlen', defic]; omega
        · rcases List.mem_cons.mp hz with rfl | hzQ
          · exact .inl rfl
          · exact .inr (hQ_sub z hzQ)
      · have hsh2 : NiceShovel C (w j) [v j, v₀] (a j) (b j) := hr ▸ hshov j
        have hrl : (rest j).length = 2 := by rw [hr]; rfl
        have hvj_base : v j ∈ baseSet j := by
          have hvj_ne : v j ≠ v₀ := fun h ↦ hv₀_not j (h ▸ (isNiceBowtieAt_iff.mp (hB (idx j))).1)
          simp only [baseSet, hle, ↓reduceIte, Finset.mem_erase, List.mem_toFinset]
          exact ⟨hvj_ne, by simp [base, hr]⟩
        have hvjQ : v j ∉ Q := fun h ↦ by
          rcases (hQmem (v j)).mp h with h1 | h1 | h1 | hu
          · exact hwne h1.symm
          · exact hdY.2.1 (by simp [hr, h1])
          · exact hdY.2.2.1 (by simp [hr, h1])
          · exact (Finset.mem_sdiff.mp (hUj_sub j hu)).2
              (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj_base⟩))
        have hP1 : IsPCPathList C (v j :: Q) := by
          refine hQ.cons_top hvjQ fun hQ2 hvjq0 hq01 heq ↦ ?_
          have hq1_ne : w j ≠ Q[1]'(by omega) := hQ0 ▸ hq01
          have hc1 := hQcol (by omega) hq1_ne hdY.2.2.2.1.symm hdY.2.2.2.2.symm
          have heq' : C.get (w j) (v j) hwne = C.get (w j) (Q[1]'(by omega)) hq1_ne :=
            (top_get_congr hQ0.symm rfl _ hvjq0.symm).trans
              ((top_get_symm C hvjq0.symm).trans
                (heq.trans (top_get_congr hQ0 rfl hq01 hq1_ne)))
          exact hc1.elim
            (fun h ↦ hsh2.first_ne_left hwne hdY.2.2.2.1.symm (heq'.trans h))
            (fun h ↦ hsh2.first_ne_right hwne hdY.2.2.2.2.symm (heq'.trans h))
        have hv₀Q : v₀ ∉ v j :: Q := fun h ↦ by
          rcases List.mem_cons.mp h with h1 | hQ'
          · exact hv₀_not j (h1 ▸ (isNiceBowtieAt_iff.mp (hB (idx j))).1)
          · rcases hQ_sub v₀ hQ' with hb | hu
            · exact hv₀_not j (hbaseSet_sub j hb)
            · exact (Finset.mem_sdiff.mp (hUj_sub j hu)).2 (Finset.mem_insert_self v₀ _)
        have hP : IsPCPathList C (v₀ :: v j :: Q) := by
          refine hP1.cons_top hv₀Q fun _ hv₀v hvjq0 heq ↦ ?_
          have hpc := hsh2.isPCPathList
          have hcol3 := hpc.top_color_ne (i := 0) (by simp) hwne hv₀v.symm
          have heq' : C.get (w j) (v j) hwne = C.get (v j) v₀ hv₀v.symm :=
            ((top_get_symm C hwne).trans
              (top_get_congr rfl hQ0.symm hwne.symm hvjq0)).trans
              (heq.symm.trans (top_get_symm C hv₀v))
          exact hcol3 heq'
        refine ⟨v₀ :: v j :: Q, hP, rfl, ?_, fun z hz ↦ ?_, fun _ ↦ rfl⟩
        · simp only [List.length_cons, hQlen', defic]; omega
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact .inl rfl
          · rcases List.mem_cons.mp hz' with rfl | hzQ
            · exact .inr (.inl hvj_base)
            · exact .inr (hQ_sub z hzQ)
  choose P hP hPhead hPlen hPsub hP1 using hleg_ex
  refine hasProperlyColoredCopy_spiderGraph_of_legs hℓ_pos hP hPhead hPlen ?_ ?_
  · intro j₁ j₂ hne z hz₁ hz₂
    by_contra hzv
    rcases (hPsub j₁ z hz₁).resolve_left hzv with hb₁ | hu₁ <;>
      rcases (hPsub j₂ z hz₂).resolve_left hzv with hb₂ | hu₂
    · exact (Finset.disjoint_left.mp (hbaseSet_disj hne)) hb₁ hb₂
    · exact (Finset.mem_sdiff.mp (hUj_sub j₂ hu₂)).2
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hb₁⟩))
    · exact (Finset.mem_sdiff.mp (hUj_sub j₁ hu₁)).2
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, hb₂⟩))
    · exact (Finset.disjoint_left.mp (hUj_disj j₁ j₂ hne)) hu₁ hu₂
  · intro j₁ j₂ hne h₁ h₂
    have h1eq : (P j₁)[1]'(by rw [hPlen j₁]; have := hℓ_pos j₁; omega) = v j₁ := hP1 j₁ _
    have h2eq : (P j₂)[1]'(by rw [hPlen j₂]; have := hℓ_pos j₂; omega) = v j₂ := hP1 j₂ _
    have h1' : v₀ ≠ v j₁ := h1eq ▸ h₁
    have h2' : v₀ ≠ v j₂ := h2eq ▸ h₂
    intro heq
    exact hv_col_ne j₁ j₂ hne h1' h2'
      ((top_get_congr rfl h1eq.symm h1' h₁).trans
        (heq.trans (top_get_congr rfl h2eq h₂ h2')))

end CaseOne

section DirectedToOctopus

variable {V K : Type*}

/-- Translating a directed tree star $T^*_{\ell_2,\dots,\ell_k}$ in the auxiliary digraph `D` on
`H₁` into a nice octopus $O^*_{\ell_2,\dots,\ell_k}$ in `(K_V, C)`. -/
theorem directedTreeStar_to_niceOctopus {H₁ : Finset V}
    {C : TopEdgeLabeling V K} (hC : IsMonoTriangleFree C)
    (f : H₁ → K) (D : Digraph H₁)
    (part : H₁ → {c : K // ∃ u : H₁, f u = c})
    (hpart : ∀ u, part u = ⟨f u, u, rfl⟩)
    (hD_adj : ∀ u v : H₁, D.Adj u v → ∃ h : u.1 ≠ v.1, C.get u.1 v.1 h = f u ∧ f u ≠ f v)
    (hD : IsMonoC3FreeTournament D part)
    {k : ℕ} {ℓ' : Fin (k - 1) → ℕ}
    {u x y : H₁} {P : Fin (k - 1) → List H₁}
    (hT : DirectedTreeStar D u x y P ℓ') :
    IsNiceOctopus C u.1 x.1 y.1 (fun i ↦ (P i).reverse.map Subtype.val) ℓ' := by
  rcases directedTreeStar_iff.mp hT with ⟨hxy, hux, huy, hpath, hlen, hlast, hnot, hdisj⟩
  obtain ⟨hux_ne, hux_col, _⟩ := hD_adj u x hux
  obtain ⟨huy_ne, huy_col, _⟩ := hD_adj u y huy
  have hce : IsCenterEdge C x.1 y.1 u.1 :=
    centerEdge_of_monoTriangleFree hC hux_ne huy_ne (Subtype.coe_ne_coe.mpr hxy)
      (hux_col.trans huy_col.symm)
  have hpc_rev : ∀ i : Fin (k - 1), IsPCPathList C ((P i).reverse.map Subtype.val) := by
    intro i
    have hpc_fwd : IsPCPathList C ((P i).map Subtype.val) := by
      refine isPCPathList_iff.mpr ⟨fun h ↦ (hpath i).ne_nil (List.map_eq_nil_iff.mp h),
        (hpath i).nodup.map Subtype.val_injective, ?_, fun m hm ↦ ?_⟩
      · rw [List.isChain_iff_getElem]
        intro m hm; rw [List.length_map] at hm; rw [List.getElem_map, List.getElem_map]
        exact (hD_adj _ _ ((List.isChain_iff_getElem.mp (hpath i).isChain) m hm)).choose
      · rw [List.length_map] at hm
        have hadj1 := (List.isChain_iff_getElem.mp (hpath i).isChain) m (by omega)
        have hadj2 := (List.isChain_iff_getElem.mp (hpath i).isChain) (m + 1) hm
        obtain ⟨h1, hc1, hne1⟩ := hD_adj _ _ hadj1
        obtain ⟨h2, hc2, _⟩ := hD_adj _ _ hadj2
        refine ⟨by rw [List.getElem_map, List.getElem_map]; exact h1,
          by rw [List.getElem_map, List.getElem_map]; exact h2, fun heq ↦ hne1 ?_⟩
        rw [← hc1, ← hc2]
        exact (top_get_congr (List.getElem_map ..).symm (List.getElem_map ..).symm h1 _).trans
          (heq.trans (top_get_congr (List.getElem_map ..) (List.getElem_map ..) _ h2))
    simpa [List.map_reverse] using hpc_fwd.reverse
  have hhead_rev : ∀ i : Fin (k - 1), ((P i).reverse.map Subtype.val).head? = some u.1 := by
    intro i; rw [List.head?_map, List.head?_reverse, hlast i]; rfl
  have hrev_cons : ∀ i : Fin (k - 1),
      (P i).reverse.map Subtype.val = u.1 :: ((P i).reverse.map Subtype.val).tail := by
    intro i
    cases h : (P i).reverse.map Subtype.val with
    | nil => have hh := hhead_rev i; rw [h] at hh; simp at hh
    | cons a as =>
      have ha : a = u.1 := Option.some.inj (by simpa [h] using hhead_rev i)
      subst ha; rfl
  have hpenult : ∀ (i : Fin (k - 1)) (h2 : 2 ≤ ((P i).reverse.map Subtype.val).length),
      ∃ w : H₁, w ∈ P i ∧ w.1 = ((P i).reverse.map Subtype.val)[1]'(by omega) ∧ D.Adj w u := by
    intro i h2
    rw [List.length_map, List.length_reverse] at h2
    let m := (P i).length - 2
    have hm1 : m + 1 < (P i).length := by omega
    have hadj := (List.isChain_iff_getElem.mp (hpath i).isChain) m hm1
    have hlast_eq : (P i)[m + 1]'hm1 = u := by
      have h1 := List.getLast?_eq_some_getLast (hpath i).ne_nil
      have h2' := Option.some.inj (h1.symm.trans (hlast i))
      rw [← h2', List.getLast_eq_getElem]; congr 1; omega
    refine ⟨(P i)[m]'(by omega), List.getElem_mem _, ?_, hlast_eq ▸ hadj⟩
    rw [List.getElem_map, List.getElem_reverse]; congr 2
  rw [isNiceOctopus_def]
  refine ⟨hce, fun i ↦ by simp [hlen i], hhead_rev, ?_, ?_, ?_, ?_⟩
  · intro i
    refine niceShovel_iff.mpr ⟨by rw [← hrev_cons i]; exact hpc_rev i,
      fun h ↦ (hnot i).1 (by
        rw [← hrev_cons i, List.mem_map] at h
        obtain ⟨z, hz, hzeq⟩ := h
        exact Subtype.ext hzeq ▸ List.mem_reverse.mp hz),
      fun h ↦ (hnot i).2 (by
        rw [← hrev_cons i, List.mem_map] at h
        obtain ⟨z, hz, hzeq⟩ := h
        exact Subtype.ext hzeq ▸ List.mem_reverse.mp hz),
      hce, fun w₂ rest' hrest hw₂ _ _ ↦ ?_⟩
    have heqL : (P i).reverse.map Subtype.val = u.1 :: w₂ :: rest' := by rw [hrev_cons i, hrest]
    have hlen2 : 2 ≤ ((P i).reverse.map Subtype.val).length := by rw [heqL]; simp
    obtain ⟨w, -, hw1, hwu⟩ := hpenult i hlen2
    have hw_eq : w.1 = w₂ := by
      have : ((P i).reverse.map Subtype.val)[1]'(by omega) = w₂ := by simp [heqL]
      exact hw1.trans this
    obtain ⟨hwu_ne, hwu_col, hfw_ne⟩ := hD_adj w u hwu
    have hcol_uw : C.get u.1 w₂ hw₂ = f w := by
      rw [top_get_symm C hw₂]
      exact (top_get_congr hw_eq.symm rfl hw₂.symm hwu_ne).trans hwu_col
    rw [hcol_uw, hux_col, huy_col]
    exact ⟨hfw_ne, hfw_ne⟩
  · intro i
    refine ⟨fun h ↦ (hnot i).1 ?_, fun h ↦ (hnot i).2 ?_⟩
    · obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp h
      exact Subtype.ext hzeq ▸ List.mem_reverse.mp hz
    · obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp h
      exact Subtype.ext hzeq ▸ List.mem_reverse.mp hz
  · intro i j hij z hzi hzj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hzi
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hzj
    exact congrArg Subtype.val
      (hdisj i j hij a (List.mem_reverse.mp ha) (Subtype.ext hab.symm ▸ List.mem_reverse.mp hb))
  · intro i j hi hj hij h₁ h₂
    obtain ⟨w₁, hw₁P, hw₁_eq, hw₁u⟩ := hpenult i hi
    obtain ⟨w₂, hw₂P, hw₂_eq, hw₂u⟩ := hpenult j hj
    obtain ⟨hw₁_ne, hw₁_col, _⟩ := hD_adj w₁ u hw₁u
    obtain ⟨hw₂_ne, hw₂_col, _⟩ := hD_adj w₂ u hw₂u
    have hc1 : C.get u.1 (((P i).reverse.map Subtype.val)[1]'(by omega)) h₁ = f w₁ := by
      rw [top_get_symm C h₁]
      exact (top_get_congr hw₁_eq.symm rfl h₁.symm hw₁_ne).trans hw₁_col
    have hc2 : C.get u.1 (((P j).reverse.map Subtype.val)[1]'(by omega)) h₂ = f w₂ := by
      rw [top_get_symm C h₂]
      exact (top_get_congr hw₂_eq.symm rfl h₂.symm hw₂_ne).trans hw₂_col
    rw [hc1, hc2]
    intro hf_eq
    have hw_ne : w₁ ≠ w₂ := fun heq ↦
      hD.multipartite.isLoopless.not_adj_self u
        (hdisj i j hij w₁ hw₁P (heq ▸ hw₂P) ▸ hw₁u)
    have hpart_eq : part w₁ = part w₂ := by
      rw [hpart w₁, hpart w₂]; exact Subtype.ext hf_eq
    exact hD.not_adj_both_of_ne_part_eq hw_ne hpart_eq hw₁u hw₂u

end DirectedToOctopus

end Papers.arxiv_2403_09082
