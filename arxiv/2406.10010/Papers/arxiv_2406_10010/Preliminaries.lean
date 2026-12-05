module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schlögl, Roman Kuznets, Giorgio
   Cignarale, "Consistent Update Synthesis via Privatized Beliefs", arXiv:2406.10010 (v1),
   https://arxiv.org/abs/2406.10010v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10010.Defs

/-!
# Modal Equivalence, Bisimilarity Preservation, K45 Normalization, and Invariance

Preliminary semantic and syntactic results from Schlögl–Kuznets–Cignarale, *Consistent Update
Synthesis via Privatized Beliefs* (`arXiv:2406.10010v1`, Sections 2–4):
modal equivalence from (group) bisimilarity, bisimilarity between pointed and product updates,
preservation of (group) bisimilarity under product and pointed updates, $\mathcal{K}45$ DBI normal
form reduction, $G$-bisimilarity invariance of DBI goal formulas, and propositional invariance under
updates.

## Main declarations

- `Papers.arxiv_2406_10010.bisme_all`, `Papers.arxiv_2406_10010.bisme_group`: bisimilarity
  implies modal equivalence and $G$-bisimilarity implies $G$-indistinguishability (`bisme`).
- `Papers.arxiv_2406_10010.pointedUpdate_isBisimulationBetween_prodUpdate`,
  `Papers.arxiv_2406_10010.pointedUpdate_bisimilarBetween_prodUpdate_world`,
  `Papers.arxiv_2406_10010.pointedUpdate_bisimilarBetween_prodUpdate`,
  `Papers.arxiv_2406_10010.pointedUpdate_satisfies_iff_prodUpdate_world`,
  `Papers.arxiv_2406_10010.pointedUpdate_satisfies_iff_prodUpdate`: diagonal bisimulation and
  modal equivalence between $\mathcal{M} \odot \mathcal{U}$ and $\mathcal{M} \otimes \mathcal{U}$
  (`th:sameupdates`).
- `Papers.arxiv_2406_10010.prodUpdate_bisimilarBetween`,
  `Papers.arxiv_2406_10010.prodUpdate_groupBisimilarBetween`,
  `Papers.arxiv_2406_10010.pointedUpdate_bisimilarBetween`,
  `Papers.arxiv_2406_10010.pointedUpdate_groupBisimilarBetween`: preservation of bisimilarity and
  $G$-bisimilarity under product and pointed updates (`th:updatepreserve`).
- `Papers.arxiv_2406_10010.k45_box_box_iff`, `Papers.arxiv_2406_10010.k45_box_and_box_iff`,
  `Papers.arxiv_2406_10010.k45_box_and_distrib_iff`,
  `Papers.arxiv_2406_10010.exists_k45_normal_form`: $\mathcal{K}45$ equivalences and existence of
  a $\mathcal{K}45$-equivalent DBI normal form for every DBI goal formula.
- `Papers.arxiv_2406_10010.GroupBisimilarBetween.satisfies_of_isDBIGoalFormula`,
  `Papers.arxiv_2406_10010.GroupBisimilarBetween.satisfies_of_isDBINormal`: $G$-bisimilarity
  preserves DBI goal formulas with target agents in $G$ (`lem:Gbisimgoal`).
- `Papers.arxiv_2406_10010.prodUpdate_satisfies_iff_of_isPropositional`,
  `Papers.arxiv_2406_10010.pointedUpdate_satisfies_iff_of_isPropositional`: propositional
  formulas are invariant under product and pointed updates (`lem:prop_upd_stay`).

## Source correspondence

- `main.tex`: `bisme_all`, `bisme_group`.
- `main.tex`:
  `pointedUpdate_isBisimulationBetween_prodUpdate`,
  `pointedUpdate_bisimilarBetween_prodUpdate_world`,
  `pointedUpdate_bisimilarBetween_prodUpdate`, `pointedUpdate_satisfies_iff_prodUpdate_world`,
  `pointedUpdate_satisfies_iff_prodUpdate`.
- `main.tex`:
  `prodUpdate_bisimilarBetween`, `prodUpdate_groupBisimilarBetween`,
  `pointedUpdate_bisimilarBetween`, `pointedUpdate_groupBisimilarBetween`.
- `main.tex` (L1052–1057): `k45_box_box_iff`,
  `k45_box_and_box_iff`, `k45_box_and_distrib_iff`, `exists_k45_normal_form`.
- `main.tex`:
  `GroupBisimilarBetween.satisfies_of_isDBIGoalFormula`.
- `main.tex`:
  `prodUpdate_satisfies_iff_of_isPropositional`, `pointedUpdate_satisfies_iff_of_isPropositional`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_10010

open MultiModal

section BisimilarityAndUpdates

universe u v w w₁ w₂ e e₁ e₂

variable {I : Type u} {P : Type v}
  {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}
  {E : Type e} {E₁ : Type e₁} {E₂ : Type e₂}

/-- Pointed multimodal bisimilarity implies modal equivalence (`bisme`, item 1). -/
theorem bisme_all {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂) :
    Formula.ModalEquiv R₁ V₁ w₁ R₂ V₂ w₂ :=
  h.modalEquiv

/-- Pointed $G$-bisimilarity implies $G$-indistinguishability (`bisme`, item 2). -/
theorem bisme_group {G : Set I} {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂) :
    Formula.GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂ :=
  h.groupModalEquiv

/-- The diagonal inclusion relation `{ q | q.1.1 = q.2 }` is a multimodal bisimulation between
the pointed update $\mathcal{M} \odot \mathcal{U}$ and the product update
$\mathcal{M} \otimes \mathcal{U}$ (`th:sameupdates`). -/
theorem pointedUpdate_isBisimulationBetween_prodUpdate
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} (hw : (pre α).KripkeSatisfies R V w) :
    IsBisimulationBetween
      (pointedUpdateRel R V Q pre w α hw) (pointedUpdateVal R V Q pre w α hw)
      (prodUpdateRel R V Q pre) (prodUpdateVal R V pre)
      { q : PointedUpdateWorld R V Q pre w α hw × ProdUpdateWorld R V pre | q.1.1 = q.2 } := by
  rintro x y (hxy : x.1 = y)
  refine ⟨fun p ↦ ?_, fun i x' hx' ↦ ?_, fun i y' hy' ↦ ?_⟩
  · simp only [mem_pointedUpdateVal_iff, mem_prodUpdateVal_iff, hxy]
  · rw [mem_pointedUpdateRel_iff] at hx'
    refine ⟨x'.1, ?_, rfl⟩
    rw [mem_prodUpdateRel_iff, ← hxy]
    exact hx'
  · have hy'_rel := mem_prodUpdateRel_iff.mp hy'
    have hxy' : x.1.1 = y.1 := congrArg Subtype.val hxy
    rw [← hxy'] at hy'_rel
    refine ⟨⟨y', PointedUpdateReachable.step i x.2 hy'_rel.1 hy'_rel.2⟩, ?_, rfl⟩
    exact mem_pointedUpdateRel_iff.mpr hy'_rel

/-- Every reachable world `x` in the pointed update $\mathcal{M} \odot \mathcal{U}$ is bisimilar
to its underlying pair `x.1` in the product update $\mathcal{M} \otimes \mathcal{U}$
(`th:sameupdates`). -/
theorem pointedUpdate_bisimilarBetween_prodUpdate_world
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} {hw : (pre α).KripkeSatisfies R V w}
    (x : PointedUpdateWorld R V Q pre w α hw) :
    BisimilarBetween
      (pointedUpdateRel R V Q pre w α hw) (pointedUpdateVal R V Q pre w α hw) x
      (prodUpdateRel R V Q pre) (prodUpdateVal R V pre) x.1 :=
  ⟨_, pointedUpdate_isBisimulationBetween_prodUpdate hw, rfl⟩

/-- Pointed and product updates are bisimilar at the distinguished world $(w, \alpha)$
(`th:sameupdates`). -/
theorem pointedUpdate_bisimilarBetween_prodUpdate
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} (hw : (pre α).KripkeSatisfies R V w) :
    BisimilarBetween
      (pointedUpdateRel R V Q pre w α hw) (pointedUpdateVal R V Q pre w α hw)
      (pointedUpdatePoint w α hw)
      (prodUpdateRel R V Q pre) (prodUpdateVal R V pre)
      (prodUpdatePoint w α hw) := by
  have hpt : (pointedUpdatePoint (Q := Q) w α hw).1 = prodUpdatePoint w α hw :=
    Subtype.ext (Prod.ext pointedUpdatePoint_fst pointedUpdatePoint_snd)
  simpa only [hpt] using
    pointedUpdate_bisimilarBetween_prodUpdate_world (Q := Q) (pointedUpdatePoint w α hw)

/-- Satisfaction at any world `x` of $\mathcal{M} \odot \mathcal{U}$ coincides with satisfaction
at `x.1` in $\mathcal{M} \otimes \mathcal{U}$ (`th:sameupdates`). -/
theorem pointedUpdate_satisfies_iff_prodUpdate_world
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} {hw : (pre α).KripkeSatisfies R V w}
    (x : PointedUpdateWorld R V Q pre w α hw) (φ : Formula I P) :
    φ.KripkeSatisfies (pointedUpdateRel R V Q pre w α hw)
      (pointedUpdateVal R V Q pre w α hw) x ↔
    φ.KripkeSatisfies (prodUpdateRel R V Q pre) (prodUpdateVal R V pre) x.1 :=
  (pointedUpdate_bisimilarBetween_prodUpdate_world x).modalEquiv φ

/-- Pointed and product updates satisfy the exact same multimodal formulas at the distinguished
world $(w, \alpha)$ (`th:sameupdates`). -/
theorem pointedUpdate_satisfies_iff_prodUpdate
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} (hw : (pre α).KripkeSatisfies R V w) (φ : Formula I P) :
    φ.KripkeSatisfies (pointedUpdateRel R V Q pre w α hw)
      (pointedUpdateVal R V Q pre w α hw) (pointedUpdatePoint w α hw) ↔
    φ.KripkeSatisfies (prodUpdateRel R V Q pre) (prodUpdateVal R V pre)
      (prodUpdatePoint w α hw) :=
  (pointedUpdate_bisimilarBetween_prodUpdate hw).modalEquiv φ

export MultiModal (prodUpdate_bisimilarBetween prodUpdate_groupBisimilarBetween)

/-- Pointed updates preserve bisimilarity (`th:updatepreserve`). -/
theorem pointedUpdate_bisimilarBetween
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {w₁ : W₁} {w₂ : W₂} {α₁ : E₁} {α₂ : E₂}
    (hm : BisimilarBetween R₁ V₁ w₁ R₂ V₂ w₂)
    (hu : ActionBisimilarBetween Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (hw₁ : (pre₁ α₁).KripkeSatisfies R₁ V₁ w₁) :
    ∃ hw₂ : (pre₂ α₂).KripkeSatisfies R₂ V₂ w₂,
      BisimilarBetween
        (pointedUpdateRel R₁ V₁ Q₁ pre₁ w₁ α₁ hw₁)
        (pointedUpdateVal R₁ V₁ Q₁ pre₁ w₁ α₁ hw₁)
        (pointedUpdatePoint w₁ α₁ hw₁)
        (pointedUpdateRel R₂ V₂ Q₂ pre₂ w₂ α₂ hw₂)
        (pointedUpdateVal R₂ V₂ Q₂ pre₂ w₂ α₂ hw₂)
        (pointedUpdatePoint w₂ α₂ hw₂) := by
  obtain ⟨hw₂, hprod⟩ := MultiModal.prodUpdate_bisimilarBetween hm hu hw₁
  refine ⟨hw₂, (pointedUpdate_bisimilarBetween_prodUpdate hw₁).trans ?_⟩
  exact hprod.trans (pointedUpdate_bisimilarBetween_prodUpdate hw₂).symm

/-- Pointed updates preserve $G$-bisimilarity when both updates are defined
(`th:updatepreserve`). -/
theorem pointedUpdate_groupBisimilarBetween {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂}
    {Q₁ : I → SetRel E₁ E₁} {pre₁ : E₁ → Formula I P}
    {Q₂ : I → SetRel E₂ E₂} {pre₂ : E₂ → Formula I P}
    {w₁ : W₁} {w₂ : W₂} {α₁ : E₁} {α₂ : E₂}
    (hm : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    (hu : ActionGroupBisimilarBetween G Q₁ pre₁ α₁ Q₂ pre₂ α₂)
    (hw₁ : (pre₁ α₁).KripkeSatisfies R₁ V₁ w₁)
    (hw₂ : (pre₂ α₂).KripkeSatisfies R₂ V₂ w₂) :
    GroupBisimilarBetween G
      (pointedUpdateRel R₁ V₁ Q₁ pre₁ w₁ α₁ hw₁)
      (pointedUpdateVal R₁ V₁ Q₁ pre₁ w₁ α₁ hw₁)
      (pointedUpdatePoint w₁ α₁ hw₁)
      (pointedUpdateRel R₂ V₂ Q₂ pre₂ w₂ α₂ hw₂)
      (pointedUpdateVal R₂ V₂ Q₂ pre₂ w₂ α₂ hw₂)
      (pointedUpdatePoint w₂ α₂ hw₂) := by
  have hprod := MultiModal.prodUpdate_groupBisimilarBetween hm hu hw₁ hw₂
  exact GroupBisimilarBetween.trans_left (pointedUpdate_bisimilarBetween_prodUpdate hw₁)
    (hprod.trans_right (pointedUpdate_bisimilarBetween_prodUpdate hw₂).symm)

end BisimilarityAndUpdates

section K45AndGoalFormulas

universe u v w w₁ w₂

variable {I : Type u} {P : Type v} {W₁ : Type w₁} {W₂ : Type w₂}

/-- In $\mathcal{K}45$, $B_i B_i \theta \equiv B_i \theta$. -/
theorem k45_box_box_iff {W : Type w} {R : I → SetRel W W} (hR : IsK45Frame R)
    {V : P → Set W} {w : W} {i : I} {θ : Formula I P} :
    (Formula.box i (Formula.box i θ)).KripkeSatisfies R V w ↔
      (Formula.box i θ).KripkeSatisfies R V w := by
  simp only [Formula.kripkeSatisfies_box]
  refine ⟨fun h z hwz ↦ h z hwz z ((hR i).2 w z z hwz hwz), fun h u hwu z huz ↦ ?_⟩
  exact h z ((hR i).1 w u z hwu huz)

/-- Conjunction distribution of belief: $B_i \theta \land B_i \eta \equiv B_i (\theta \land \eta)$.
-/
theorem k45_box_and_distrib_iff {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W}
    {i : I} {θ η : Formula I P} :
    ((Formula.box i θ).and (Formula.box i η)).KripkeSatisfies R V w ↔
      (Formula.box i (θ.and η)).KripkeSatisfies R V w := by
  simp only [Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_box]
  exact ⟨fun ⟨h₁, h₂⟩ z hwz ↦ ⟨h₁ z hwz, h₂ z hwz⟩,
    fun h ↦ ⟨fun z hwz ↦ (h z hwz).1, fun z hwz ↦ (h z hwz).2⟩⟩

/-- In $\mathcal{K}45$, $B_i (\xi \land B_i \theta) \equiv B_i (\xi \land \theta)$. -/
theorem k45_box_and_box_iff {W : Type w} {R : I → SetRel W W} (hR : IsK45Frame R)
    {V : P → Set W} {w : W} {i : I} {ξ θ : Formula I P} :
    (Formula.box i (ξ.and (Formula.box i θ))).KripkeSatisfies R V w ↔
      (Formula.box i (ξ.and θ)).KripkeSatisfies R V w := by
  rw [← k45_box_and_distrib_iff, Formula.kripkeSatisfies_and, k45_box_box_iff hR,
    ← Formula.kripkeSatisfies_and, k45_box_and_distrib_iff]

private lemma modalDepth_eq_zero_of_isPropositional {ξ : Formula I P} (h : IsPropositional ξ) :
    ξ.modalDepth = 0 := by
  induction h with
  | bot | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma modalDepth_pos_of_isDBINormal {φ : Formula I P} (h : IsDBINormal φ) :
    0 < φ.modalDepth := by
  induction h with
  | box_prop _ _ | box_prop_and _ _ _ _ | box _ _ _ => simp
  | and _ _ _ ih _ => simp [ih]

private lemma exists_box_parts {i : I} {χ : Formula I P} (h : IsDBINormal (.box i χ)) :
    ∃ (ξ : Formula I P) (ψ? : Option (Formula I P)),
      IsPropositional ξ ∧
      (ψ? = none → ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
        (Formula.box i χ).KripkeSatisfies R V w ↔ (Formula.box i ξ).KripkeSatisfies R V w) ∧
      (∀ ψ, ψ? = some ψ →
        IsDBINormal ψ ∧
        ψ.modalDepth < (Formula.box i χ).modalDepth ∧
        i ∉ targetAgents ψ ∧
        ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
          (Formula.box i χ).KripkeSatisfies R V w ↔
            (Formula.box i (ξ.and ψ)).KripkeSatisfies R V w) := by
  rcases isDBINormal_box_cases h with hξ | ⟨ξ, ψ, rfl, hξ, hψ, hi⟩ | ⟨hχ, hi⟩
  · exact ⟨χ, none, hξ, fun _ ↦ Iff.rfl, fun _ hnone ↦ absurd hnone (by simp)⟩
  · refine ⟨ξ, some ψ, hξ, fun hsome ↦ absurd hsome (by simp), fun ψ' hsome ↦ ?_⟩
    cases hsome
    refine ⟨hψ, ?_, hi, Iff.rfl⟩
    have hle : ψ.modalDepth ≤ (ξ.and ψ).modalDepth := by simp
    exact Nat.lt_succ_of_le hle
  · refine ⟨.top, some χ, isPropositional_top, fun hsome ↦ absurd hsome (by simp),
      fun ψ' hsome ↦ ?_⟩
    cases hsome
    refine ⟨hχ, Nat.lt_succ_self _, hi, ?_⟩
    intro W R V w
    simp

private lemma exists_merge_box_box {d : ℕ}
    (ih : ∀ {φ₁ φ₂ : Formula I P},
      IsDBINormal φ₁ → IsDBINormal φ₂ →
      φ₁.modalDepth ≤ d → φ₂.modalDepth ≤ d →
      ∃ ψ : Formula I P,
        IsDBINormal ψ ∧ ψ.modalDepth ≤ d ∧
        targetAgents ψ = targetAgents φ₁ ∪ targetAgents φ₂ ∧
        ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
          IsK45Frame R →
          (ψ.KripkeSatisfies R V w ↔ (φ₁.and φ₂).KripkeSatisfies R V w))
    {i : I} {χ₁ χ₂ : Formula I P}
    (h₁ : IsDBINormal (.box i χ₁)) (h₂ : IsDBINormal (.box i χ₂))
    (hd₁ : (Formula.box i χ₁).modalDepth ≤ d + 1)
    (hd₂ : (Formula.box i χ₂).modalDepth ≤ d + 1) :
    ∃ ψ : Formula I P,
      IsDBINormal ψ ∧ ψ.modalDepth ≤ d + 1 ∧
      targetAgents ψ = targetAgents (Formula.box i χ₁) ∪ targetAgents (Formula.box i χ₂) ∧
      ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
        IsK45Frame R →
        (ψ.KripkeSatisfies R V w ↔
          ((Formula.box i χ₁).and (Formula.box i χ₂)).KripkeSatisfies R V w) := by
  obtain ⟨ξ₁, ψ₁?, hξ₁, hnone₁, hsome₁⟩ := exists_box_parts.{_, _, w} h₁
  obtain ⟨ξ₂, ψ₂?, hξ₂, hnone₂, hsome₂⟩ := exists_box_parts.{_, _, w} h₂
  have hξ₁₂ : IsPropositional (ξ₁.and ξ₂) := isPropositional_and_iff.mpr ⟨hξ₁, hξ₂⟩
  have hmd₁ : ξ₁.modalDepth = 0 := modalDepth_eq_zero_of_isPropositional hξ₁
  have hmd₂ : ξ₂.modalDepth = 0 := modalDepth_eq_zero_of_isPropositional hξ₂
  rcases ψ₁? with _ | ψ₁ <;> rcases ψ₂? with _ | ψ₂
  · refine ⟨.box i (ξ₁.and ξ₂), IsDBINormal.box_prop i hξ₁₂, ?_, ?_, ?_⟩
    · simp [hmd₁, hmd₂]
    · simp
    · intro W R V w _
      rw [Formula.kripkeSatisfies_and, hnone₁ rfl, hnone₂ rfl, ← Formula.kripkeSatisfies_and,
        k45_box_and_distrib_iff]
  · obtain ⟨hψ₂, hlt₂, hi₂, heq₂⟩ := hsome₂ ψ₂ rfl
    have hdψ₂ : ψ₂.modalDepth ≤ d := Nat.le_of_lt_succ (lt_of_lt_of_le hlt₂ hd₂)
    refine ⟨.box i ((ξ₁.and ξ₂).and ψ₂), IsDBINormal.box_prop_and i hξ₁₂ hψ₂ hi₂, ?_, ?_, ?_⟩
    · simp [hmd₁, hmd₂, hdψ₂]
    · simp
    · intro W R V w _
      rw [Formula.kripkeSatisfies_and, hnone₁ rfl, heq₂]
      simp only [Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_and]
      exact ⟨fun h ↦ ⟨fun v hv ↦ (h v hv).1.1, fun v hv ↦ ⟨(h v hv).1.2, (h v hv).2⟩⟩,
        fun ⟨h1, h2⟩ v hv ↦ ⟨⟨h1 v hv, (h2 v hv).1⟩, (h2 v hv).2⟩⟩
  · obtain ⟨hψ₁, hlt₁, hi₁, heq₁⟩ := hsome₁ ψ₁ rfl
    have hdψ₁ : ψ₁.modalDepth ≤ d := Nat.le_of_lt_succ (lt_of_lt_of_le hlt₁ hd₁)
    refine ⟨.box i ((ξ₁.and ξ₂).and ψ₁), IsDBINormal.box_prop_and i hξ₁₂ hψ₁ hi₁, ?_, ?_, ?_⟩
    · simp [hmd₁, hmd₂, hdψ₁]
    · simp
    · intro W R V w _
      rw [Formula.kripkeSatisfies_and, heq₁, hnone₂ rfl]
      simp only [Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_and]
      exact ⟨fun h ↦ ⟨fun v hv ↦ ⟨(h v hv).1.1, (h v hv).2⟩, fun v hv ↦ (h v hv).1.2⟩,
        fun ⟨h1, h2⟩ v hv ↦ ⟨⟨(h1 v hv).1, h2 v hv⟩, (h1 v hv).2⟩⟩
  · obtain ⟨hψ₁, hlt₁, hi₁, heq₁⟩ := hsome₁ ψ₁ rfl
    obtain ⟨hψ₂, hlt₂, hi₂, heq₂⟩ := hsome₂ ψ₂ rfl
    have hdψ₁ : ψ₁.modalDepth ≤ d := Nat.le_of_lt_succ (lt_of_lt_of_le hlt₁ hd₁)
    have hdψ₂ : ψ₂.modalDepth ≤ d := Nat.le_of_lt_succ (lt_of_lt_of_le hlt₂ hd₂)
    obtain ⟨ψ, hψ, hdψ, htaψ, heqψ⟩ := ih hψ₁ hψ₂ hdψ₁ hdψ₂
    have hiψ : i ∉ targetAgents ψ := by
      rw [htaψ]
      exact fun hmem ↦ hmem.elim hi₁ hi₂
    refine ⟨.box i ((ξ₁.and ξ₂).and ψ), IsDBINormal.box_prop_and i hξ₁₂ hψ hiψ, ?_, ?_, ?_⟩
    · simp [hmd₁, hmd₂, hdψ]
    · simp
    · intro W R V w hR
      rw [Formula.kripkeSatisfies_and, heq₁, heq₂]
      simp only [Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_and]
      refine ⟨fun h ↦ ⟨fun v hv ↦ ⟨(h v hv).1.1, ?_⟩, fun v hv ↦ ⟨(h v hv).1.2, ?_⟩⟩,
        fun ⟨h1, h2⟩ v hv ↦ ⟨⟨(h1 v hv).1, (h2 v hv).1⟩, ?_⟩⟩
      · exact ((heqψ hR).mp (h v hv).2).1
      · exact ((heqψ hR).mp (h v hv).2).2
      · exact (heqψ hR).mpr ⟨(h1 v hv).2, (h2 v hv).2⟩

private lemma exists_insert_box {d : ℕ}
    (ih : ∀ {φ₁ φ₂ : Formula I P},
      IsDBINormal φ₁ → IsDBINormal φ₂ →
      φ₁.modalDepth ≤ d → φ₂.modalDepth ≤ d →
      ∃ ψ : Formula I P,
        IsDBINormal ψ ∧ ψ.modalDepth ≤ d ∧
        targetAgents ψ = targetAgents φ₁ ∪ targetAgents φ₂ ∧
        ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
          IsK45Frame R →
          (ψ.KripkeSatisfies R V w ↔ (φ₁.and φ₂).KripkeSatisfies R V w))
    {i : I} {χ : Formula I P} (hb : IsDBINormal (.box i χ))
    (hdb : (Formula.box i χ).modalDepth ≤ d + 1) :
    ∀ {φ : Formula I P}, IsDBINormal φ → φ.modalDepth ≤ d + 1 →
      ∃ ψ : Formula I P,
        IsDBINormal ψ ∧ ψ.modalDepth ≤ d + 1 ∧
        targetAgents ψ = {i} ∪ targetAgents φ ∧
        ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
          IsK45Frame R →
          (ψ.KripkeSatisfies R V w ↔ ((Formula.box i χ).and φ).KripkeSatisfies R V w) := by
  classical
  intro φ hφ hdφ
  induction hφ with
  | @box_prop j ξ hξ =>
    by_cases hij : i = j
    · subst hij
      simpa using exists_merge_box_box ih hb (IsDBINormal.box_prop i hξ) hdb hdφ
    · refine ⟨(Formula.box i χ).and (.box j ξ),
        IsDBINormal.and hb (IsDBINormal.box_prop j hξ) ?_, ?_, ?_, ?_⟩
      · simp [hij]
      · rw [Formula.modalDepth_def]; exact max_le hdb hdφ
      · simp
      · intro W R V w _; exact Iff.rfl
  | @box_prop_and j ξ ψ hξ hψ hj =>
    by_cases hij : i = j
    · subst hij
      simpa using exists_merge_box_box ih hb (IsDBINormal.box_prop_and i hξ hψ hj) hdb hdφ
    · refine ⟨(Formula.box i χ).and (.box j (ξ.and ψ)),
        IsDBINormal.and hb (IsDBINormal.box_prop_and j hξ hψ hj) ?_, ?_, ?_, ?_⟩
      · simp [hij]
      · rw [Formula.modalDepth_def]; exact max_le hdb hdφ
      · simp
      · intro W R V w _; exact Iff.rfl
  | @box j ψ hψ hj =>
    by_cases hij : i = j
    · subst hij
      simpa using exists_merge_box_box ih hb (IsDBINormal.box i hψ hj) hdb hdφ
    · refine ⟨(Formula.box i χ).and (.box j ψ),
        IsDBINormal.and hb (IsDBINormal.box j hψ hj) ?_, ?_, ?_, ?_⟩
      · simp [hij]
      · rw [Formula.modalDepth_def]; exact max_le hdb hdφ
      · simp
      · intro W R V w _; exact Iff.rfl
  | @and φ₁ φ₂ hφ₁ hφ₂ hdisj ih₁ ih₂ =>
    have hd₁ : φ₁.modalDepth ≤ d + 1 := le_trans (le_max_left _ _) hdφ
    have hd₂ : φ₂.modalDepth ≤ d + 1 := le_trans (le_max_right _ _) hdφ
    by_cases hi₁ : i ∈ targetAgents φ₁
    · obtain ⟨ψ₁, hψ₁, hdψ₁, hta₁, heq₁⟩ := ih₁ hd₁
      have hta₁' : targetAgents ψ₁ = targetAgents φ₁ := by
        rw [hta₁, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hi₁)]
      have hdisj' : Disjoint (targetAgents ψ₁) (targetAgents φ₂) := by
        rw [hta₁']; exact hdisj
      refine ⟨ψ₁.and φ₂, IsDBINormal.and hψ₁ hφ₂ hdisj', ?_, ?_, ?_⟩
      · simp [hdψ₁, hd₂]
      · rw [targetAgents_and, hta₁', targetAgents_and]
        symm
        exact Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (Set.mem_union_left _ hi₁))
      · intro W R V w hR
        simp only [Formula.kripkeSatisfies_and, heq₁ hR, and_assoc]
    · by_cases hi₂ : i ∈ targetAgents φ₂
      · obtain ⟨ψ₂, hψ₂, hdψ₂, hta₂, heq₂⟩ := ih₂ hd₂
        have hta₂' : targetAgents ψ₂ = targetAgents φ₂ := by
          rw [hta₂, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hi₂)]
        have hdisj' : Disjoint (targetAgents φ₁) (targetAgents ψ₂) := by
          rw [hta₂']; exact hdisj
        refine ⟨φ₁.and ψ₂, IsDBINormal.and hφ₁ hψ₂ hdisj', ?_, ?_, ?_⟩
        · simp [hd₁, hdψ₂]
        · rw [targetAgents_and, hta₂', targetAgents_and]
          symm
          exact Set.union_eq_self_of_subset_left
            (Set.singleton_subset_iff.mpr (Set.mem_union_right _ hi₂))
        · intro W R V w hR
          simp only [Formula.kripkeSatisfies_and, heq₂ hR]
          exact ⟨fun ⟨h1, hb', h2⟩ ↦ ⟨hb', h1, h2⟩, fun ⟨hb', h1, h2⟩ ↦ ⟨h1, hb', h2⟩⟩
      · have hdisj' : Disjoint (targetAgents (Formula.box i χ)) (targetAgents (φ₁.and φ₂)) := by
          simp [hi₁, hi₂]
        refine ⟨(Formula.box i χ).and (φ₁.and φ₂),
          IsDBINormal.and hb (IsDBINormal.and hφ₁ hφ₂ hdisj) hdisj', ?_, ?_, ?_⟩
        · rw [Formula.modalDepth_def]; exact max_le hdb hdφ
        · simp
        · intro W R V w _; exact Iff.rfl

private lemma exists_merge_normal_aux : ∀ d : ℕ,
    ∀ {φ₁ φ₂ : Formula I P},
      IsDBINormal φ₁ → IsDBINormal φ₂ →
      φ₁.modalDepth ≤ d → φ₂.modalDepth ≤ d →
      ∃ ψ : Formula I P,
        IsDBINormal ψ ∧ ψ.modalDepth ≤ d ∧
        targetAgents ψ = targetAgents φ₁ ∪ targetAgents φ₂ ∧
        ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
          IsK45Frame R →
          (ψ.KripkeSatisfies R V w ↔ (φ₁.and φ₂).KripkeSatisfies R V w)
  | 0, _, _, h₁, _, hd₁, _ => by
    exfalso
    have hpos := modalDepth_pos_of_isDBINormal h₁
    omega
  | d + 1, φ₁, φ₂, h₁, h₂, hd₁, hd₂ => by
    have ih : ∀ {a b : Formula I P},
        IsDBINormal a → IsDBINormal b →
        a.modalDepth ≤ d → b.modalDepth ≤ d →
        ∃ ψ : Formula I P,
          IsDBINormal ψ ∧ ψ.modalDepth ≤ d ∧
          targetAgents ψ = targetAgents a ∪ targetAgents b ∧
          ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
            IsK45Frame R →
            (ψ.KripkeSatisfies R V w ↔ (a.and b).KripkeSatisfies R V w) :=
      fun ha hb hda hdb ↦ exists_merge_normal_aux d ha hb hda hdb
    induction h₁ generalizing φ₂ with
    | box_prop i hξ =>
      simpa using exists_insert_box ih (IsDBINormal.box_prop i hξ) hd₁ h₂ hd₂
    | box_prop_and i hξ hψ hi =>
      simpa using exists_insert_box ih (IsDBINormal.box_prop_and i hξ hψ hi) hd₁ h₂ hd₂
    | box i hψ hi =>
      simpa using exists_insert_box ih (IsDBINormal.box i hψ hi) hd₁ h₂ hd₂
    | @and a b ha hb _ iha ihb =>
      have hda : a.modalDepth ≤ d + 1 := le_trans (le_max_left _ _) hd₁
      have hdb : b.modalDepth ≤ d + 1 := le_trans (le_max_right _ _) hd₁
      obtain ⟨r, hr, hdr, htar, heqr⟩ := ihb φ₂ h₂ hdb hd₂
      obtain ⟨ψ, hψ, hdψ, htaψ, heqψ⟩ := iha r hr hda hdr
      refine ⟨ψ, hψ, hdψ, ?_, ?_⟩
      · rw [htaψ, htar, targetAgents_and, Set.union_assoc]
      · intro W R V w hR
        simp only [Formula.kripkeSatisfies_and] at heqr heqψ ⊢
        rw [heqψ hR, heqr hR, and_assoc]

private lemma exists_merge_normal {φ₁ φ₂ : Formula I P}
    (h₁ : IsDBINormal φ₁) (h₂ : IsDBINormal φ₂) :
    ∃ ψ : Formula I P,
      IsDBINormal ψ ∧
      ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
        IsK45Frame R →
        (ψ.KripkeSatisfies R V w ↔ (φ₁.and φ₂).KripkeSatisfies R V w) := by
  obtain ⟨ψ, hψ, _, _, heq⟩ :=
    exists_merge_normal_aux.{_, _, w} (max φ₁.modalDepth φ₂.modalDepth)
      h₁ h₂ (le_max_left _ _) (le_max_right _ _)
  exact ⟨ψ, hψ, heq⟩

private lemma exists_box_normal (i : I) {φ : Formula I P} (h : IsDBINormal φ) :
    ∃ ψ : Formula I P,
      IsDBINormal ψ ∧
      ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
        IsK45Frame R →
        (ψ.KripkeSatisfies R V w ↔ (Formula.box i φ).KripkeSatisfies R V w) := by
  classical
  induction h with
  | box_prop j hξ =>
    by_cases hij : i = j
    · subst hij
      refine ⟨.box i _, IsDBINormal.box_prop i hξ, fun hR ↦ (k45_box_box_iff hR).symm⟩
    · refine ⟨.box i (.box j _), IsDBINormal.box i (IsDBINormal.box_prop j hξ) ?_,
        fun _ ↦ Iff.rfl⟩
      simp [hij]
  | box_prop_and j hξ hψ hj =>
    by_cases hij : i = j
    · subst hij
      refine ⟨.box i _, IsDBINormal.box_prop_and i hξ hψ hj,
        fun hR ↦ (k45_box_box_iff hR).symm⟩
    · refine ⟨.box i (.box j _), IsDBINormal.box i (IsDBINormal.box_prop_and j hξ hψ hj) ?_,
        fun _ ↦ Iff.rfl⟩
      simp [hij]
  | box j hψ hj =>
    by_cases hij : i = j
    · subst hij
      refine ⟨.box i _, IsDBINormal.box i hψ hj, fun hR ↦ (k45_box_box_iff hR).symm⟩
    · refine ⟨.box i (.box j _), IsDBINormal.box i (IsDBINormal.box j hψ hj) ?_,
        fun _ ↦ Iff.rfl⟩
      simp [hij]
  | @and φ₁ φ₂ h₁ h₂ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, heq₁⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, heq₂⟩ := ih₂
    obtain ⟨ψ, hψ, heq⟩ := exists_merge_normal.{_, _, w} hψ₁ hψ₂
    refine ⟨ψ, hψ, fun {W} R V w hR ↦ ?_⟩
    rw [heq hR, Formula.kripkeSatisfies_and, heq₁ hR, heq₂ hR, ← Formula.kripkeSatisfies_and,
      k45_box_and_distrib_iff]

/-- Every DBI goal formula has a DBI normal form that is $\mathcal{K}45$-equivalent on all
transitive and euclidean frames (`main.tex`, L1052–1057). -/
theorem exists_k45_normal_form {φ : Formula I P} (hφ : IsDBIGoalFormula φ) :
    ∃ φ' : Formula I P, IsDBINormal φ' ∧
      ∀ {W : Type w} {R : I → SetRel W W} {V : P → Set W} {w : W},
        IsK45Frame R → (φ.KripkeSatisfies R V w ↔ φ'.KripkeSatisfies R V w) := by
  induction hφ with
  | box_prop i hξ =>
    exact ⟨.box i _, IsDBINormal.box_prop i hξ, fun _ ↦ Iff.rfl⟩
  | @box_prop_and i ξ ψ hξ hψ ih =>
    obtain ⟨ψ', hψ', heqψ⟩ := ih
    obtain ⟨χ, hχ, heqχ⟩ := exists_box_normal.{_, _, w} i hψ'
    obtain ⟨φ', hφ', heq⟩ := exists_merge_normal.{_, _, w} (IsDBINormal.box_prop i hξ) hχ
    refine ⟨φ', hφ', fun {W} R V w hR ↦ ?_⟩
    rw [heq hR, Formula.kripkeSatisfies_and, heqχ hR, ← Formula.kripkeSatisfies_and,
      k45_box_and_distrib_iff]
    simp only [Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_and]
    exact ⟨fun h v hv ↦ ⟨(h v hv).1, (heqψ hR).mp (h v hv).2⟩,
      fun h v hv ↦ ⟨(h v hv).1, (heqψ hR).mpr (h v hv).2⟩⟩
  | @and φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨φ₁', h₁', heq₁⟩ := ih₁
    obtain ⟨φ₂', h₂', heq₂⟩ := ih₂
    obtain ⟨φ', hφ', heq⟩ := exists_merge_normal.{_, _, w} h₁' h₂'
    refine ⟨φ', hφ', fun {W} R V w hR ↦ ?_⟩
    rw [heq hR, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and, heq₁ hR, heq₂ hR]
  | @box i ψ hψ ih =>
    obtain ⟨ψ', hψ', heqψ⟩ := ih
    obtain ⟨φ', hφ', heqχ⟩ := exists_box_normal.{_, _, w} i hψ'
    refine ⟨φ', hφ', fun {W} R V w hR ↦ ?_⟩
    rw [heqχ hR]
    simp only [Formula.kripkeSatisfies_box]
    exact ⟨fun h v hv ↦ (heqψ hR).mp (h v hv), fun h v hv ↦ (heqψ hR).mpr (h v hv)⟩

/-- $G$-bisimilarity preserves satisfaction of any DBI goal formula whose target agents belong to
$G$ (`lem:Gbisimgoal`). -/
theorem GroupBisimilarBetween.satisfies_of_isDBIGoalFormula {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    {φ : Formula I P} (hφ : IsDBIGoalFormula φ) (hsub : targetAgents φ ⊆ G) :
    φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ := by
  have heq : Formula.GroupModalEquiv G R₁ V₁ w₁ R₂ V₂ w₂ := bisme_group h
  induction hφ with
  | box_prop i _ | box_prop_and i _ _ _ | box i _ _ =>
    exact heq i (hsub (Set.mem_singleton i)) _
  | and _ _ ih₁ ih₂ =>
    rw [targetAgents_and, Set.union_subset_iff] at hsub
    simp only [Formula.kripkeSatisfies_and, ih₁ hsub.1, ih₂ hsub.2]

/-- $G$-bisimilarity preserves satisfaction of any DBI normal formula whose target agents belong to
$G$ (`lem:Gbisimgoal`). -/
theorem GroupBisimilarBetween.satisfies_of_isDBINormal {G : Set I}
    {R₁ : I → SetRel W₁ W₁} {V₁ : P → Set W₁} {w₁ : W₁}
    {R₂ : I → SetRel W₂ W₂} {V₂ : P → Set W₂} {w₂ : W₂}
    (h : GroupBisimilarBetween G R₁ V₁ w₁ R₂ V₂ w₂)
    {φ : Formula I P} (hφ : IsDBINormal φ) (hsub : targetAgents φ ⊆ G) :
    φ.KripkeSatisfies R₁ V₁ w₁ ↔ φ.KripkeSatisfies R₂ V₂ w₂ :=
  GroupBisimilarBetween.satisfies_of_isDBIGoalFormula h hφ.isDBIGoalFormula hsub

end K45AndGoalFormulas

section PropositionalInvariance

universe u v w e

variable {I : Type u} {P : Type v} {W : Type w} {E : Type e}

/-- Purely propositional formulas are invariant under product updates (`lem:prop_upd_stay`). -/
theorem prodUpdate_satisfies_iff_of_isPropositional
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    (x : ProdUpdateWorld R V pre) {ξ : Formula I P} (hξ : IsPropositional ξ) :
    ξ.KripkeSatisfies (prodUpdateRel R V Q pre) (prodUpdateVal R V pre) x ↔
      ξ.KripkeSatisfies R V x.1.1 := by
  induction hξ with
  | bot => simp
  | var p => exact prodUpdate_satisfies_var x p
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Purely propositional formulas are invariant under pointed updates (`lem:prop_upd_stay`). -/
theorem pointedUpdate_satisfies_iff_of_isPropositional
    {R : I → SetRel W W} {V : P → Set W} {Q : I → SetRel E E} {pre : E → Formula I P}
    {w : W} {α : E} {hw : (pre α).KripkeSatisfies R V w}
    (x : PointedUpdateWorld R V Q pre w α hw) {ξ : Formula I P} (hξ : IsPropositional ξ) :
    ξ.KripkeSatisfies (pointedUpdateRel R V Q pre w α hw)
      (pointedUpdateVal R V Q pre w α hw) x ↔
    ξ.KripkeSatisfies R V x.1.1.1 :=
  (pointedUpdate_satisfies_iff_prodUpdate_world x _).trans
    (prodUpdate_satisfies_iff_of_isPropositional x.1 hξ)

end PropositionalInvariance

end Papers.arxiv_2406_10010
