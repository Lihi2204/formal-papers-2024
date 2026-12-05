module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenDecision
public import Papers.arxiv_2412_11191.ForcingAutomorphisms

/-!
# Finite Bit-Flip Automorphisms, Unrestricted Symmetric Forcing, and Small-Domain Decisions

Formalizes finite coordinate bit-flip automorphisms and unrestricted symmetric forcing and
small-domain decision lemmas from Section 2.5 ("The Cohen model") of Damian Głodkowski and Piotr
Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms (`\label{symmetric-condition}`,
`main.tex:590-672`).
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass

namespace Papers.arxiv_2412_11191

/-! ### 1. Explicit Compatibility and Union-Symmetry -/

namespace CohenCond

section SymmetricUnion

universe u

variable {I : Type u}

/-- If `p` is $(\sigma, S_1, S_2)$-symmetric for an involution `σ` with $\sigma[S_1] = S_2$ and
$\sigma \upharpoonright (S_1 \cap S_2) = \mathrm{Id}_{S_1 \cap S_2}$, and `q ≤ p` satisfies
$(\mathrm{dom}(q) \setminus \mathrm{dom}(p)) \cap S_2 \subseteq S_1$, then `q` is compatible
with $\sigma^{\mathbb{P}}(q \upharpoonright S_1)$. -/
theorem compat_permLiftCond_restrict {σ : Equiv.Perm I} (hσ : ∀ α, σ (σ α) = α)
    {S₁ S₂ : Set I} (hS : σ '' S₁ = S₂) (hid : ∀ α ∈ S₁ ∩ S₂, σ α = α)
    {p q : CohenCond I} (hp : IsSymmetricCond σ S₁ S₂ p) (hqp : q ≤ p)
    (hdom : ((q.dom : Set I) \ (p.dom : Set I)) ∩ S₂ ⊆ S₁) :
    q.compat (permLiftCond σ (q.restrict S₁)) := by
  have hsymm_eq : σ.symm = σ := Equiv.ext fun α ↦ σ.injective (by simp [hσ α])
  rintro ⟨α, b₁⟩ hq₁ ⟨α', b₂⟩ hlift hαEq; dsimp only at hαEq; subst hαEq
  rw [mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hlift
  obtain ⟨hq₂, hσαS₁⟩ := hlift
  have hαS₂ : α ∈ S₂ := hS ▸ ⟨σ α, hσαS₁, hσ α⟩
  by_cases hαp : α ∈ p.dom
  · obtain ⟨b', hbp⟩ := mem_dom_iff.mp hαp
    have hbpS₂ : (α, b') ∈ (p.restrict S₂).graph := mem_restrict_graph.mpr ⟨hbp, hαS₂⟩
    rw [← hp, mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hbpS₂
    exact (q.singleVal (α, b₁) hq₁ (α, b') (hqp hbp) rfl).trans
      (q.singleVal (σ α, b₂) hq₂ (σ α, b') (hqp hbpS₂.1) rfl).symm
  · rw [hid α ⟨hdom ⟨⟨mem_dom_iff.mpr ⟨b₁, hq₁⟩, hαp⟩, hαS₂⟩, hαS₂⟩] at hq₂
    exact q.singleVal (α, b₁) hq₁ (α, b₂) hq₂ rfl

/-- If `p` is $(\sigma, S_1, S_2)$-symmetric for an involution `σ` with $\sigma[S_1] = S_2$ and
$\sigma \upharpoonright (S_1 \cap S_2) = \mathrm{Id}_{S_1 \cap S_2}$, and `q ≤ p` satisfies
$(\mathrm{dom}(q) \setminus \mathrm{dom}(p)) \cap S_2 \subseteq S_1$, then the union condition
$r = q \cup \sigma^{\mathbb{P}}(q \upharpoonright S_1)$ is $(\sigma, S_1, S_2)$-symmetric. -/
theorem isSymmetricCond_union_permLiftCond_restrict {σ : Equiv.Perm I}
    (hσ : ∀ α, σ (σ α) = α) {S₁ S₂ : Set I} (hS : σ '' S₁ = S₂)
    (hid : ∀ α ∈ S₁ ∩ S₂, σ α = α) {p q : CohenCond I}
    (hp : IsSymmetricCond σ S₁ S₂ p) (hqp : q ≤ p)
    (hdom : ((q.dom : Set I) \ (p.dom : Set I)) ∩ S₂ ⊆ S₁) :
    IsSymmetricCond σ S₁ S₂ (q.union (permLiftCond σ (q.restrict S₁))
      (compat_permLiftCond_restrict hσ hS hid hp hqp hdom)) := by
  have hsymm_eq : σ.symm = σ := Equiv.ext fun α ↦ σ.injective (by simp [hσ α])
  have hS_iff : ∀ α, σ α ∈ S₁ ↔ α ∈ S₂ := fun α ↦ ⟨fun h ↦ hS ▸ ⟨σ α, h, hσ α⟩, fun h ↦ by
    obtain ⟨β, hβS₁, hβEq⟩ := hS ▸ h; exact (by rw [← hβEq, hσ β] : σ α = β) ▸ hβS₁⟩
  ext ⟨α, b⟩; simp only [mem_permLiftCond_graph, mem_restrict_graph, mem_union_graph, hsymm_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hq | ⟨hq', hαS₁⟩, hσαS₁⟩
    · exact ⟨.inr ⟨hq, hσαS₁⟩, (hS_iff α).mp hσαS₁⟩
    · exact ⟨.inl (by simpa [hσ α] using hq'), (hS_iff α).mp hσαS₁⟩
  · rintro ⟨hq | ⟨hq', hσαS₁⟩, hαS₂⟩
    · have hσαS₁ : σ α ∈ S₁ := (hS_iff α).mpr hαS₂
      by_cases hαp : α ∈ p.dom
      · obtain ⟨b', hbp⟩ := mem_dom_iff.mp hαp
        obtain rfl : b = b' := q.singleVal (α, b) hq (α, b') (hqp hbp) rfl
        have hbpS₂ : (α, b) ∈ (p.restrict S₂).graph := mem_restrict_graph.mpr ⟨hbp, hαS₂⟩
        rw [← hp, mem_permLiftCond_graph, mem_restrict_graph, hsymm_eq] at hbpS₂
        exact ⟨.inl (hqp hbpS₂.1), hσαS₁⟩
      · have hαS₁ : α ∈ S₁ := hdom ⟨⟨mem_dom_iff.mpr ⟨b, hq⟩, hαp⟩, hαS₂⟩
        rw [hσ α, hid α ⟨hαS₁, hαS₂⟩]; exact ⟨.inl hq, hαS₁⟩
    · exact ⟨.inl hq', hσαS₁⟩

end SymmetricUnion

end CohenCond

/-! ### 2. Finite Coordinate Bit-Flip Automorphisms on Conditions and Names -/

section BitFlipAutomorphisms

universe u

private noncomputable def flipCoord {I : Type u} (F : Finset I) (x : I × Bool) : I × Bool := by
  classical exact (x.1, if x.1 ∈ F then !x.2 else x.2)

private theorem flipCoord_involutive {I : Type u} (F : Finset I) (x : I × Bool) :
    flipCoord F (flipCoord F x) = x := by
  classical rcases x with ⟨α, b⟩; by_cases hα : α ∈ F <;> simp [flipCoord, hα]

/-- Finite coordinate bit-flip automorphism on `CohenCond I`, negating `p(α)` for `α ∈ F` and
leaving `p(α)` unchanged for `α ∉ F`. -/
noncomputable def bitFlipCond {I : Type u} (F : Finset I) (p : CohenCond I) : CohenCond I where
  graph := by classical exact p.graph.image (flipCoord F)
  singleVal := by
    classical
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    simp only [flipCoord] at hab; rw [Prod.ext hab (p.singleVal x hx y hy hab)]

private theorem mem_bitFlipCond_graph_flipCoord {I : Type u} {F : Finset I} {p : CohenCond I}
    {x : I × Bool} : x ∈ (bitFlipCond F p).graph ↔ flipCoord F x ∈ p.graph := by
  classical simp only [bitFlipCond, Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (flipCoord_involutive F y).symm ▸ hy,
    fun hx ↦ ⟨flipCoord F x, hx, flipCoord_involutive F x⟩⟩

/-- Graph membership characterization for `bitFlipCond F p`. -/
theorem mem_bitFlipCond_graph {I : Type u} {F : Finset I} {p : CohenCond I} {α : I} {b : Bool} :
    (α, b) ∈ (bitFlipCond F p).graph ↔
      (α ∈ F ∧ (α, !b) ∈ p.graph) ∨ (α ∉ F ∧ (α, b) ∈ p.graph) := by
  classical rw [mem_bitFlipCond_graph_flipCoord]; by_cases hα : α ∈ F <;> simp [flipCoord, hα]

private theorem mem_bitFlipCond_graph_of_mem {I : Type u} {F : Finset I} {p : CohenCond I}
    {α : I} (hα : α ∈ F) {b : Bool} : (α, b) ∈ (bitFlipCond F p).graph ↔ (α, !b) ∈ p.graph := by
  simp [mem_bitFlipCond_graph, hα]

private theorem mem_bitFlipCond_graph_of_notMem {I : Type u} {F : Finset I} {p : CohenCond I}
    {α : I} (hα : α ∉ F) {b : Bool} : (α, b) ∈ (bitFlipCond F p).graph ↔ (α, b) ∈ p.graph := by
  simp [mem_bitFlipCond_graph, hα]

/-- Flipping bits on `F` preserves the domain of any Cohen condition. -/
@[simp] theorem bitFlipCond_dom {I : Type u} (F : Finset I) (p : CohenCond I) :
    (bitFlipCond F p).dom = p.dom := by
  ext α; simp only [CohenCond.mem_dom_iff, mem_bitFlipCond_graph]
  by_cases hα : α ∈ F
  · simp only [hα, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨!b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨!b, by simpa using hb⟩⟩
  · simp [hα]

/-- Flipping bits on the empty condition yields the empty condition. -/
@[simp] theorem bitFlipCond_empty {I : Type u} (F : Finset I) :
    bitFlipCond F (CohenCond.empty : CohenCond I) = CohenCond.empty := by
  ext ⟨α, b⟩; simp [mem_bitFlipCond_graph, CohenCond.empty_graph]

/-- Flipping bits on `F` is an involution on `CohenCond I`. -/
@[simp] theorem bitFlipCond_involutive {I : Type u} (F : Finset I) (p : CohenCond I) :
    bitFlipCond F (bitFlipCond F p) = p := by
  ext x; rw [mem_bitFlipCond_graph_flipCoord, mem_bitFlipCond_graph_flipCoord, flipCoord_involutive]

/-- `bitFlipCond F` is an order-automorphism of `CohenCond I`. -/
@[simp] theorem bitFlipCond_le_iff {I : Type u} {F : Finset I} {p q : CohenCond I} :
    bitFlipCond F q ≤ bitFlipCond F p ↔ q ≤ p := by
  simp only [CohenCond.le_def]; refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h2 := h (by rwa [mem_bitFlipCond_graph_flipCoord, flipCoord_involutive] :
      flipCoord F x ∈ (bitFlipCond F p).graph)
    rwa [mem_bitFlipCond_graph_flipCoord, flipCoord_involutive] at h2
  · rw [mem_bitFlipCond_graph_flipCoord] at hx ⊢; exact h hx

/-- `bitFlipCond F` commutes with domain restriction to any subset `S : Set I`. -/
theorem bitFlipCond_restrict {I : Type u} (F : Finset I) (S : Set I) (p : CohenCond I) :
    bitFlipCond F (p.restrict S) = (bitFlipCond F p).restrict S := by
  classical ext x; simp [mem_bitFlipCond_graph_flipCoord, flipCoord]

/-- `bitFlipCond F` fixes any condition `q` whose domain is disjoint from `F`. -/
theorem bitFlipCond_eq_of_disjoint_dom {I : Type u} {F : Finset I} {q : CohenCond I}
    (hdisj : ∀ α ∈ F, α ∉ q.dom) : bitFlipCond F q = q := by
  ext ⟨α, b⟩; by_cases hα : α ∈ F
  · rw [mem_bitFlipCond_graph_of_mem hα]
    exact ⟨fun hb ↦ (hdisj α hα (CohenCond.mem_dom_iff.mpr ⟨!b, hb⟩)).elim,
      fun hb ↦ (hdisj α hα (CohenCond.mem_dom_iff.mpr ⟨b, hb⟩)).elim⟩
  · exact mem_bitFlipCond_graph_of_notMem hα

private theorem pair_toZFSet_mem_cohenLeSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) {q p : CohenCond (OmegaTwoIdx M)} :
    ZFSet.pair q.toZFSet p.toZFSet ∈ cohenLeSet M ↔ q ≤ p := by
  rw [pair_mem_cohenLeSet_iff hM hΩ₂]
  exact ⟨fun ⟨q', p', hq, hp, hle⟩ ↦
    CohenCond.toZFSet_injective hq ▸ CohenCond.toZFSet_injective hp ▸ hle,
    fun hle ↦ ⟨q, p, rfl, rfl, hle⟩⟩

/-- Set-theoretic action of `bitFlipCond F` on `cohenPSet M`, extending identically outside
`cohenPSet M`. -/
noncomputable def bitFlipZF {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (z : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if h : ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet then
    (bitFlipCond F (Classical.choose h)).toZFSet else z

/-- Action of `bitFlipZF F` on `p.toZFSet`. -/
theorem bitFlipZF_toZFSet {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (p : CohenCond (OmegaTwoIdx M)) : bitFlipZF F p.toZFSet = (bitFlipCond F p).toZFSet := by
  classical have h : ∃ q : CohenCond (OmegaTwoIdx M), p.toZFSet = q.toZFSet := ⟨p, rfl⟩
  simp only [bitFlipZF, h, ↓reduceDIte]
  rw [CohenCond.toZFSet_injective (Classical.choose_spec h).symm]

@[simp] private theorem bitFlipZF_empty {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M)) :
    bitFlipZF F ∅ = ∅ := by
  rw [← CohenCond.toZFSet_empty (M := M), bitFlipZF_toZFSet, bitFlipCond_empty,
    CohenCond.toZFSet_empty]

@[simp] private theorem bitFlipZF_involutive {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (z : ZFSet.{u}) : bitFlipZF F (bitFlipZF F z) = z := by
  classical by_cases h : ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet
  · obtain ⟨p, rfl⟩ := h; rw [bitFlipZF_toZFSet, bitFlipZF_toZFSet, bitFlipCond_involutive]
  · simp [bitFlipZF, h]

private theorem bitFlipZF_mem_cohenPSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) {z : ZFSet.{u}} :
    bitFlipZF F z ∈ cohenPSet M ↔ z ∈ cohenPSet M := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨q, hq⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    rw [← bitFlipZF_involutive F z, hq, bitFlipZF_toZFSet]
    exact (mem_cohenPSet_iff hM hΩ₂).mpr ⟨_, rfl⟩
  · obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    rw [bitFlipZF_toZFSet]; exact (mem_cohenPSet_iff hM hΩ₂).mpr ⟨_, rfl⟩

private theorem bitFlipZF_pair_mem_cohenLeSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) {q' p' : ZFSet.{u}} :
    ZFSet.pair (bitFlipZF F q') (bitFlipZF F p') ∈ cohenLeSet M ↔
      ZFSet.pair q' p' ∈ cohenLeSet M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q₁, p₁, hq₁, hp₁, hle⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp h
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr ⟨bitFlipCond F q₁, bitFlipCond F p₁,
      by rw [← bitFlipZF_involutive F q', hq₁, bitFlipZF_toZFSet],
      by rw [← bitFlipZF_involutive F p', hp₁, bitFlipZF_toZFSet], bitFlipCond_le_iff.mpr hle⟩
  · obtain ⟨q, p, rfl, rfl, hle⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp h
    rw [bitFlipZF_toZFSet, bitFlipZF_toZFSet, pair_toZFSet_mem_cohenLeSet_iff hM hΩ₂]
    exact bitFlipCond_le_iff.mpr hle

private noncomputable def bitFlipNameElem {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u}) (z : x) : ZFSet.{u} := by
  classical exact if h : ∃ y p, z.1 = ZFSet.pair y p then
    let y := Classical.choose h; let p := Classical.choose (Classical.choose_spec h)
    have hEq : z.1 = ZFSet.pair y p := Classical.choose_spec (Classical.choose_spec h)
    {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem (hEq ▸ z.2))) (bitFlipZF F p)} else {z.1}

private theorem bitFlipNameElem_of_pair {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    {y p : ZFSet.{u}} (hmem : ZFSet.pair y p ∈ x) :
    bitFlipNameElem F x ih ⟨ZFSet.pair y p, hmem⟩ =
      {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem hmem)) (bitFlipZF F p)} := by
  classical have h : ∃ y' p', (⟨ZFSet.pair y p, hmem⟩ : x).1 = ZFSet.pair y' p' := ⟨y, p, rfl⟩
  simp only [bitFlipNameElem, h, ↓reduceDIte]
  have hEq : ZFSet.pair y p =
      ZFSet.pair (Classical.choose h) (Classical.choose (Classical.choose_spec h)) :=
    Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨hy', hp'⟩ := ZFSet.pair_injective hEq
  have h1 : ih (Classical.choose h) (ZFSet.rank_lt_of_pair_mem (hEq ▸ hmem)) =
      ih y (ZFSet.rank_lt_of_pair_mem hmem) := by congr 1; exact hy'.symm
  rw [h1, ← hp']

private theorem bitFlipNameElem_of_not_pair {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    (z : x) (h : ¬ ∃ y p, z.1 = ZFSet.pair y p) : bitFlipNameElem F x ih z = {z.1} := by
  classical simp [bitFlipNameElem, h]

/-- Recursive name automorphism induced by `bitFlipCond F`:
`bitFlipName F τ = {(bitFlipName F y, bitFlipZF F p) : (y, p) ∈ τ}`. -/
noncomputable def bitFlipName {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M)) :
    ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) fun x ih ↦
    ZFSet.iUnion (bitFlipNameElem F x ih)

/-- Ordered-pair membership characterization for `bitFlipName F x`. -/
theorem pair_mem_bitFlipName_iff {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (x y' p' : ZFSet.{u}) : ZFSet.pair y' p' ∈ bitFlipName F x ↔
      ∃ y p, ZFSet.pair y p ∈ x ∧ y' = bitFlipName F y ∧ p' = bitFlipZF F p := by
  classical
  have hfix : bitFlipName F x = ZFSet.iUnion (bitFlipNameElem F x fun y _ ↦ bitFlipName F y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) _ x
  rw [hfix, ZFSet.mem_iUnion]; refine ⟨?_, fun ⟨y, p, hmem, hy, hp⟩ ↦ ⟨⟨ZFSet.pair y p, hmem⟩, ?_⟩⟩
  · rintro ⟨⟨z, hzx⟩, hz⟩; by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp; rw [bitFlipNameElem_of_pair, ZFSet.mem_singleton] at hz
      exact ⟨y, p, hzx, (ZFSet.pair_injective hz).1, (ZFSet.pair_injective hz).2⟩
    · rw [bitFlipNameElem_of_not_pair _ _ _ _ hp, ZFSet.mem_singleton] at hz
      exact (hp ⟨y', p', hz.symm⟩).elim
  · rw [bitFlipNameElem_of_pair, ZFSet.mem_singleton, hy, hp]

/-- Non-pair elements of `x` are fixed under `bitFlipName F`. -/
theorem nonpair_mem_bitFlipName_iff {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    {x z : ZFSet.{u}} (hnp : ¬ ∃ y p, z = ZFSet.pair y p) : z ∈ bitFlipName F x ↔ z ∈ x := by
  classical
  have hfix : bitFlipName F x = ZFSet.iUnion (bitFlipNameElem F x fun y _ ↦ bitFlipName F y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) _ x
  rw [hfix, ZFSet.mem_iUnion]; refine ⟨?_, fun hzx ↦ ⟨⟨z, hzx⟩, ?_⟩⟩
  · rintro ⟨⟨w, hwx⟩, hw⟩; by_cases hp : ∃ y p, w = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp; rw [bitFlipNameElem_of_pair, ZFSet.mem_singleton] at hw
      exact (hnp ⟨_, _, hw⟩).elim
    · rw [bitFlipNameElem_of_not_pair _ _ _ _ hp, ZFSet.mem_singleton] at hw; rwa [hw]
  · rw [bitFlipNameElem_of_not_pair _ _ _ _ hnp, ZFSet.mem_singleton]

/-- `bitFlipName F` is an involution on `ZFSet.{u}`. -/
@[simp] theorem bitFlipName_involutive {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (x : ZFSet.{u}) : bitFlipName F (bitFlipName F x) = x := by
  classical induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z; by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp; rw [pair_mem_bitFlipName_iff]
      refine ⟨?_, fun hzx ↦ ⟨bitFlipName F y, bitFlipZF F p,
        (pair_mem_bitFlipName_iff F x _ _).mpr ⟨y, p, hzx, rfl, rfl⟩,
        (ih y (ZFSet.rank_lt_of_pair_mem hzx)).symm, (bitFlipZF_involutive F p).symm⟩⟩
      rintro ⟨y', p', hmem', hyEq, hpEq⟩
      obtain ⟨y₀, p₀, hmem₀, rfl, rfl⟩ := (pair_mem_bitFlipName_iff F x y' p').mp hmem'
      rw [ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀)] at hyEq
      rw [bitFlipZF_involutive] at hpEq; rwa [hyEq, hpEq]
    · rw [nonpair_mem_bitFlipName_iff F hp, nonpair_mem_bitFlipName_iff F hp]

/-- Canonical check names `ZFSet.checkName ∅ z` are invariant under `bitFlipName F`. -/
@[simp] theorem bitFlipName_checkName {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M))
    (z : ZFSet.{u}) : bitFlipName F (ZFSet.checkName ∅ z) = ZFSet.checkName ∅ z := by
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h z ih =>
    ext w; by_cases hp : ∃ y p, w = ZFSet.pair y p
    · obtain ⟨y', p', rfl⟩ := hp; rw [pair_mem_bitFlipName_iff, ZFSet.pfa_mem_check_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, q, hu, rfl, rfl⟩; obtain ⟨y, hyz, hEq⟩ := ZFSet.pfa_mem_check_iff.mp hu
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨y, hyz, by rw [ih y (ZFSet.rank_lt_of_mem hyz), bitFlipZF_empty]⟩
      · rintro ⟨y, hyz, hEq⟩; obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨ZFSet.checkName ∅ y, ∅, ZFSet.pfa_mem_check_iff.mpr ⟨y, hyz, rfl⟩,
          (ih y (ZFSet.rank_lt_of_mem hyz)).symm, (bitFlipZF_empty F).symm⟩
    · exact nonpair_mem_bitFlipName_iff F hp

/-- Any name `τ` with `HasSupport S₁ τ` is fixed by `bitFlipName F` whenever `F` is disjoint
from `S₁`. -/
theorem bitFlipName_eq_of_hasSupport {M : ZFClass.{u}} {S₁ : Set (OmegaTwoIdx M)}
    {τ : ZFSet.{u}} (hτ : HasSupport S₁ τ) {F : Finset (OmegaTwoIdx M)}
    (hdisj : ∀ α ∈ F, α ∉ S₁) : bitFlipName F τ = τ := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    ext z; by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp; rw [pair_mem_bitFlipName_iff]; refine ⟨?_, fun hmem ↦ ?_⟩
      · rintro ⟨y₀, p₀, hmem₀, rfl, rfl⟩
        obtain ⟨⟨q, rfl, hqS⟩, hy₀⟩ := (hasSupport_iff.mp hτ) y₀ p₀ hmem₀
        rw [ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀) hy₀, bitFlipZF_toZFSet,
          bitFlipCond_eq_of_disjoint_dom fun α hαF hαq ↦ hdisj α hαF (hqS hαq)]; exact hmem₀
      · obtain ⟨⟨q, hqEq, hqS⟩, hy⟩ := (hasSupport_iff.mp hτ) y p hmem
        refine ⟨y, p, hmem, (ih y (ZFSet.rank_lt_of_pair_mem hmem) hy).symm, ?_⟩
        rw [hqEq, bitFlipZF_toZFSet,
          bitFlipCond_eq_of_disjoint_dom fun α hαF hαq ↦ hdisj α hαF (hqS hαq)]
    · exact nonpair_mem_bitFlipName_iff F hp

/-- `bitFlipName F` preserves any hereditary support `S`. -/
theorem hasSupport_bitFlipName {M : ZFClass.{u}} {S : Set (OmegaTwoIdx M)}
    {τ : ZFSet.{u}} (hτ : HasSupport S τ) (F : Finset (OmegaTwoIdx M)) :
    HasSupport S (bitFlipName F τ) := by
  induction τ using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h τ ih =>
    rw [hasSupport_iff]; intro y' p' hmem
    obtain ⟨y, p, hmem₀, rfl, rfl⟩ := (pair_mem_bitFlipName_iff F τ y' p').mp hmem
    obtain ⟨⟨q, rfl, hqS⟩, hy⟩ := (hasSupport_iff.mp hτ) y p hmem₀
    exact ⟨⟨bitFlipCond F q, bitFlipZF_toZFSet F q, by rwa [bitFlipCond_dom]⟩,
      ih y (ZFSet.rank_lt_of_pair_mem hmem₀) hy⟩

private theorem bitFlipZF_graph_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) :
    ((cohenPSet M).prod (cohenPSet M)).sep (fun w ↦
      ∃ p : CohenCond (OmegaTwoIdx M), w = ZFSet.pair p.toZFSet (bitFlipZF F p.toZFSet)) ∈ M := by
  classical
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hPM := cohenPSet_mem hM hΩ₂; have h0M := hrud.empty_mem; have h1M := hrud.singleton_mem h0M
  let flipPair (α : OmegaTwoIdx M) : ZFSet.{u} :=
    {ZFSet.pair (ZFSet.pair α.1 ∅) (ZFSet.pair α.1 {∅}),
      ZFSet.pair (ZFSet.pair α.1 {∅}) (ZFSet.pair α.1 ∅)}
  let movedPairs : ZFSet.{u} := ZFSet.iUnion fun α : F ↦ flipPair α.1
  have hmovedM : movedPairs ∈ M := by
    suffices ∀ G : Finset (OmegaTwoIdx M), (ZFSet.iUnion fun α : G ↦ flipPair α.1) ∈ M from this F
    intro G; induction G using Finset.induction_on with
    | empty =>
      rw [show (ZFSet.iUnion fun α : (∅ : Finset (OmegaTwoIdx M)) ↦ flipPair α.1) = ∅ by
        ext z; simp]; exact h0M
    | @insert a t _ ih =>
      have haM := htr.mem_of_mem hΩ₂ a.2
      have hfpM := hrud.upair_mem (hrud.pair_mem (hrud.pair_mem haM h0M) (hrud.pair_mem haM h1M))
        (hrud.pair_mem (hrud.pair_mem haM h1M) (hrud.pair_mem haM h0M))
      rw [show (ZFSet.iUnion fun α : (insert a t : Finset (OmegaTwoIdx M)) ↦ flipPair α.1) =
          flipPair a ∪ (ZFSet.iUnion fun α : t ↦ flipPair α.1) by
        ext z; simp only [ZFSet.mem_iUnion, ZFSet.mem_union]
        exact ⟨fun ⟨⟨k, hk⟩, hzk⟩ ↦ (Finset.mem_insert.mp hk).elim (fun h ↦ .inl (h ▸ hzk))
          fun hkt ↦ .inr ⟨⟨k, hkt⟩, hzk⟩, fun h ↦ h.elim
          (fun hza ↦ ⟨⟨a, Finset.mem_insert_self a t⟩, hza⟩)
          fun ⟨⟨k, hkt⟩, hzk⟩ ↦ ⟨⟨k, Finset.mem_insert_of_mem hkt⟩, hzk⟩⟩]
      exact hrud.union_mem hfpM ih
  let X : ZFSet.{u} := ZFSet.pfaDm movedPairs; have hXM : X ∈ M := hM.zfDom_mem hmovedM
  have hmem_moved : ∀ v z : ZFSet.{u}, ZFSet.pair v z ∈ movedPairs ↔ ∃ α ∈ F, ∃ b : Bool,
      v = ZFSet.pair α.1 (boolToZF b) ∧ z = ZFSet.pair α.1 (boolToZF (!b)) := fun v z ↦ by
    simp only [movedPairs, flipPair, ZFSet.mem_iUnion, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    refine ⟨?_, fun ⟨α, hα, b, hv, hz⟩ ↦ ?_⟩
    · rintro ⟨⟨α, hα⟩, hEq | hEq⟩ <;> obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      · exact ⟨α, hα, false, rfl, rfl⟩
      · exact ⟨α, hα, true, rfl, rfl⟩
    · cases b <;> [exact ⟨⟨α, hα⟩, .inl (by rw [hv, hz]; rfl)⟩;
        exact ⟨⟨α, hα⟩, .inr (by rw [hv, hz]; rfl)⟩]
  have hchar : ∀ (p₀ q₀ : CohenCond (OmegaTwoIdx M)), q₀ = bitFlipCond F p₀ ↔
      ∀ z : M, z.1 ∈ q₀.toZFSet ↔ (z.1 ∈ p₀.toZFSet ∧ z.1 ∉ X) ∨
        ∃ v : M, v.1 ∈ p₀.toZFSet ∧ ZFSet.pair v.1 z.1 ∈ movedPairs := fun p₀ q₀ ↦ by
    have hp₀M := p₀.toZFSet_mem hM hΩ₂; have hq₀M := q₀.toZFSet_mem hM hΩ₂
    have hrhs : ∀ z : ZFSet.{u}, ((z ∈ p₀.toZFSet ∧ z ∉ X) ∨
        ∃ v : M, v.1 ∈ p₀.toZFSet ∧ ZFSet.pair v.1 z ∈ movedPairs) ↔
        z ∈ (bitFlipCond F p₀).toZFSet := fun z ↦ by
      refine ⟨?_, fun hzq ↦ ?_⟩
      · rintro (⟨hzp, hzX⟩ | ⟨v, hvp, hmv⟩)
        · obtain ⟨⟨α, b⟩, hmem, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hzp
          have hαF : α ∉ F := fun hF ↦ hzX (ZFSet.pfa_mem_dom_i.mpr
            ⟨_, (hmem_moved _ _).mpr ⟨α, hF, b, rfl, rfl⟩⟩)
          exact CohenCond.mem_toZFSet_iff.mpr
            ⟨(α, b), (mem_bitFlipCond_graph_of_notMem hαF).mpr hmem, rfl⟩
        · obtain ⟨α, hαF, b, hvEq, rfl⟩ := (hmem_moved v.1 z).mp hmv
          rw [hvEq] at hvp; obtain ⟨⟨α', b'⟩, hmem, hpair⟩ := CohenCond.mem_toZFSet_iff.mp hvp
          dsimp only at hpair; obtain ⟨hαEq, hbEq⟩ := ZFSet.pair_injective hpair
          rw [← (Subtype.ext hαEq : α = α'), ← boolToZF_injective hbEq] at hmem
          exact CohenCond.mem_toZFSet_iff.mpr
            ⟨(α, !b), (mem_bitFlipCond_graph_of_mem hαF).mpr (by simpa using hmem), rfl⟩
      · obtain ⟨⟨α, b⟩, hmem, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hzq
        by_cases hαF : α ∈ F
        · have hv_in : ZFSet.pair α.1 (boolToZF (!b)) ∈ p₀.toZFSet :=
            CohenCond.mem_toZFSet_iff.mpr ⟨(α, !b), (mem_bitFlipCond_graph_of_mem hαF).mp hmem, rfl⟩
          exact .inr ⟨⟨_, htr.mem_of_mem hp₀M hv_in⟩, hv_in,
            (hmem_moved _ _).mpr ⟨α, hαF, !b, rfl, by simp⟩⟩
        · refine .inl ⟨CohenCond.mem_toZFSet_iff.mpr
            ⟨(α, b), (mem_bitFlipCond_graph_of_notMem hαF).mp hmem, rfl⟩, fun hX ↦ ?_⟩
          obtain ⟨w, hw⟩ := ZFSet.pfa_mem_dom_i.mp hX
          obtain ⟨α', hα'F, _, hvEq, _⟩ := (hmem_moved _ w).mp hw
          exact hαF ((Subtype.ext (ZFSet.pair_injective hvEq).1 : α = α') ▸ hα'F)
    refine ⟨by rintro rfl z; exact (hrhs z.1).symm, fun hall ↦ CohenCond.toZFSet_injective ?_⟩
    ext z; exact ⟨fun hzq ↦ (hrhs z).mp ((hall ⟨z, htr.mem_of_mem hq₀M hzq⟩).mp hzq), fun hzf ↦
      (hall ⟨z, htr.mem_of_mem ((bitFlipCond F p₀).toZFSet_mem hM hΩ₂) hzf⟩).mpr ((hrhs z).mpr hzf)⟩
  refine (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨p₀, hw⟩ ↦ ?_, fun ⟨p, q, hpP, hqP, hw, hall⟩ ↦ ?_⟩
    · rw [bitFlipZF_toZFSet] at hw
      exact ⟨⟨p₀.toZFSet, p₀.toZFSet_mem hM hΩ₂⟩,
        ⟨(bitFlipCond F p₀).toZFSet, (bitFlipCond F p₀).toZFSet_mem hM hΩ₂⟩,
        (mem_cohenPSet_iff hM hΩ₂).mpr ⟨p₀, rfl⟩,
        (mem_cohenPSet_iff hM hΩ₂).mpr ⟨bitFlipCond F p₀, rfl⟩, hw, (hchar p₀ _).mp rfl⟩
    · obtain ⟨p₀, hp₀⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hpP
      obtain ⟨q₀, hq₀⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hqP
      exact ⟨p₀, by rw [hw, hp₀, hq₀, (hchar p₀ q₀).mpr fun z ↦ by simpa [hp₀, hq₀] using hall z,
        bitFlipZF_toZFSet]⟩) <|
    ModelDef.ex <| ModelDef.ex <| (ModelDef.of_mem_const 1 ⟨cohenPSet M, hPM⟩).and <|
      (ModelDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      (ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        ((ModelDef.of_mem 0 2).and (ModelDef.of_mem_const 0 ⟨X, hXM⟩).not).or <|
        (ModelDef.ex <| (ModelDef.of_mem 0 3).and
          (mDef_pairMem_const htr ⟨movedPairs, hmovedM⟩ 0 1)))).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hPM hPM)

private noncomputable def bitFlipZFGraph {M : ZFClass.{u}} (F : Finset (OmegaTwoIdx M)) :
    ZFSet.{u} :=
  ((cohenPSet M).prod (cohenPSet M)).sep fun w ↦
    ∃ p : CohenCond (OmegaTwoIdx M), w = ZFSet.pair p.toZFSet (bitFlipZF F p.toZFSet)

private theorem bitFlipZFGraph_isForcingAut {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) :
    IsForcingAut (cohenPSet M) (cohenLeSet M) (bitFlipZFGraph F) := by
  have hFunc : ZFSet.IsFunc (cohenPSet M) (cohenPSet M) (bitFlipZFGraph F) := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp ha
    refine ⟨bitFlipZF F p.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ha, (bitFlipZF_mem_cohenPSet_iff hM hΩ₂ F).mpr ha⟩, p, rfl⟩, fun b hb ↦ ?_⟩
    obtain ⟨_, q, hEq⟩ := ZFSet.mem_sep.mp hb
    obtain ⟨hpq, hbq⟩ := ZFSet.pair_injective hEq
    exact hbq.trans (congrArg (bitFlipZF F) hpq.symm)
  have hBij : ZFSet.IsZFBijection (cohenPSet M) (cohenPSet M) (bitFlipZFGraph F) := by
    refine ⟨hFunc, fun a₁ _ a₂ _ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, p₁, hEq1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, p₂, hEq2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hEq1
      obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hEq2
      have hpEq := congrArg (bitFlipZF F) (hb₁.symm.trans hb₂)
      simp only [bitFlipZF_involutive] at hpEq
      exact ha₁.trans (hpEq.trans ha₂.symm)
    · refine ⟨bitFlipZF F b, (bitFlipZF_mem_cohenPSet_iff hM hΩ₂ F).mpr hb, ?_⟩
      obtain ⟨q, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hb
      rw [bitFlipZF_toZFSet]
      refine ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨(mem_cohenPSet_iff hM hΩ₂).mpr ⟨bitFlipCond F q, rfl⟩, hb⟩,
        bitFlipCond F q, ?_⟩
      rw [bitFlipZF_toZFSet, bitFlipCond_involutive]
  refine ⟨hBij, fun q hq p hp ↦ ?_⟩
  have hqApp : ZFSet.zfApp (bitFlipZFGraph F) q = bitFlipZF F q := by
    obtain ⟨q₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hq
    exact ZFSet.zfApp_eq_of_pair_mem hFunc.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hq, (bitFlipZF_mem_cohenPSet_iff hM hΩ₂ F).mpr hq⟩, q₀, rfl⟩)
  have hpApp : ZFSet.zfApp (bitFlipZFGraph F) p = bitFlipZF F p := by
    obtain ⟨p₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hp
    exact ZFSet.zfApp_eq_of_pair_mem hFunc.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hp, (bitFlipZF_mem_cohenPSet_iff hM hΩ₂ F).mpr hp⟩, p₀, rfl⟩)
  rw [hqApp, hpApp]
  exact (bitFlipZF_pair_mem_cohenLeSet_iff hM hΩ₂ F).symm

private theorem forcingAutAction_bitFlipZFGraph {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    forcingAutAction (cohenPSet M) (bitFlipZFGraph F) z = bitFlipZF F z := by
  classical
  by_cases hz : z ∈ cohenPSet M
  · rw [forcingAutAction_of_mem hz]
    obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    exact ZFSet.zfApp_eq_of_pair_mem (bitFlipZFGraph_isForcingAut hM hΩ₂ F).1.1.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hz, (bitFlipZF_mem_cohenPSet_iff hM hΩ₂ F).mpr hz⟩, p, rfl⟩)
  · rw [forcingAutAction_of_notMem hz]
    have hno : ¬ ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet := fun hp ↦
      hz ((mem_cohenPSet_iff hM hΩ₂).mpr hp)
    simp [bitFlipZF, hno]

private theorem forcingAutLiftName_bitFlipZFGraph {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M)) (x : ZFSet.{u}) :
    forcingAutLiftName (cohenPSet M) (bitFlipZFGraph F) x = bitFlipName F x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y', p', rfl⟩ := hp
      rw [pair_mem_forcingAutLiftName_iff, pair_mem_bitFlipName_iff]
      constructor
      · rintro ⟨y, p, hmem, rfl, rfl⟩
        exact ⟨y, p, hmem, ih y (ZFSet.rank_lt_of_pair_mem hmem),
          forcingAutAction_bitFlipZFGraph hM hΩ₂ F p⟩
      · rintro ⟨y, p, hmem, rfl, rfl⟩
        exact ⟨y, p, hmem, (ih y (ZFSet.rank_lt_of_pair_mem hmem)).symm,
          (forcingAutAction_bitFlipZFGraph hM hΩ₂ F p).symm⟩
    · rw [nonpair_mem_forcingAutLiftName_iff _ _ hp, nonpair_mem_bitFlipName_iff _ hp]

/-- Every finite bit-flip `bitFlipName F` preserves membership in a transitive `ZF`-model `M`. -/
theorem bitFlipName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M))
    {x : ZFSet.{u}} (hxM : x ∈ M) : bitFlipName F x ∈ M := by
  rw [← forcingAutLiftName_bitFlipZFGraph hM hΩ₂ F x]
  exact forcingAutLiftName_mem hM (cohenPSet_mem hM hΩ₂) (bitFlipZF_graph_mem hM hΩ₂ F)
    (bitFlipZFGraph_isForcingAut hM hΩ₂ F).1 hxM

/-- Weak forcing invariance under finite coordinate bit-flip automorphisms: for any
`F : Finset (OmegaTwoIdx M)`, any condition `p`, and any bounded `Language.set` formula `φ`,
`bitFlipCond F p` forces `φ(bitFlipName F ∘ v, bitFlipName F ∘ xs)` iff `p` forces `φ(v, xs)`. -/
theorem pfaForces_bitFlipName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (F : Finset (OmegaTwoIdx M))
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (p : CohenCond (OmegaTwoIdx M)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M (cohenPSet M) (cohenLeSet M) (bitFlipCond F p).toZFSet
      φ (fun a ↦ bitFlipName F (v a)) (fun i ↦ bitFlipName F (xs i)) ↔
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ v xs := by
  rw [← bitFlipZF_toZFSet, ← forcingAutAction_bitFlipZFGraph hM hΩ₂ F p.toZFSet]
  simp_rw [← forcingAutLiftName_bitFlipZFGraph hM hΩ₂ F]
  exact pfaForces_forcingAutAction_iff hM (cohenPSet_mem hM hΩ₂) (bitFlipZF_graph_mem hM hΩ₂ F)
    (bitFlipZFGraph_isForcingAut hM hΩ₂ F) φ p.toZFSet v xs

end BitFlipAutomorphisms

/-! ### 3. Unrestricted Symmetric Permutation and Small-Domain Decision Lemmas -/

section UnrestrictedSymmetricAndSmallDomain

universe u

private theorem modelOmegaTwo_mem_of_isZFCModel {M : ZFClass.{u}} (hM : M.IsZFCModel) :
    M.modelOmegaTwo.toZFSet ∈ M :=
  (hM.isZFModel.stInnrModelOrdSucc_spc hM.isZFModel.modelOmegaOne_spec.2.1.1).2.1.1

/-- Unrestricted support-restriction lemma: for any subset `S₁ : Set (OmegaTwoIdx M)` without
countability or ground-model definability restrictions, if `p` forces `φ(v, xs)` and every name
in `v` and `xs` has support contained in `S₁`, then `p.restrict S₁` already forces `φ(v, xs)`. -/
theorem pfaForces_restrict_of_hasSupport' {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S₁ : Set (OmegaTwoIdx M)} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (hv : ∀ a, HasSupport S₁ (v a))
    (xs : Fin n → ZFSet.{u}) (hxs : ∀ i, HasSupport S₁ (xs i))
    {p : CohenCond (OmegaTwoIdx M)}
    (hp : PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ v xs) :
    PfaForces M (cohenPSet M) (cohenLeSet M) (p.restrict S₁).toZFSet φ v xs := by
  classical
  let hzf := hM.isZFModel; have hΩ₂ := modelOmegaTwo_mem_of_isZFCModel hM
  have hP := isZFForcingPoset_cohen hzf hΩ₂
  refine forces_of_dense hP ((mem_cohenPSet_iff hzf hΩ₂).mpr ⟨p.restrict S₁, rfl⟩)
    fun rZ hrP hrle ↦ ?_
  obtain ⟨r, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂).mp hrP
  have hrle_p : r ≤ p.restrict S₁ := (pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mp hrle
  let F : Finset (OmegaTwoIdx M) := (p.dom ∩ r.dom).filter fun β ↦
    ∃ b₁ b₂ : Bool, (β, b₁) ∈ p.graph ∧ (β, b₂) ∈ r.graph ∧ b₁ ≠ b₂
  have hF_disj : ∀ β ∈ F, β ∉ S₁ := fun β hβF hβS₁ ↦ by
    obtain ⟨_, b₁, b₂, hb₁, hb₂, hne⟩ := Finset.mem_filter.mp hβF
    exact hne (r.singleVal (β, b₁) (hrle_p (CohenCond.mem_restrict_graph.mpr ⟨hb₁, hβS₁⟩))
      (β, b₂) hb₂ rfl)
  have hcompat : r.compat (bitFlipCond F p) := by
    rintro ⟨β, b_r⟩ hβr ⟨β', b'⟩ hβp hβEq; dsimp only at hβEq; subst hβEq
    by_cases hβF : β ∈ F
    · have hbp : (β, !b') ∈ p.graph := (mem_bitFlipCond_graph_of_mem hβF).mp hβp
      obtain ⟨_, b₁, b₂, hb₁, hb₂, hne⟩ := Finset.mem_filter.mp hβF
      have h1 : b₁ = !b' := p.singleVal (β, b₁) hb₁ (β, !b') hbp rfl
      have h2 : b₂ = b_r := r.singleVal (β, b₂) hb₂ (β, b_r) hβr rfl
      rw [h1, h2] at hne; cases b_r <;> cases b' <;> simp at hne ⊢
    · have hbp : (β, b') ∈ p.graph := (mem_bitFlipCond_graph_of_notMem hβF).mp hβp
      by_contra hne
      exact hβF (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
        ⟨CohenCond.mem_dom_iff.mpr ⟨b', hbp⟩, CohenCond.mem_dom_iff.mpr ⟨b_r, hβr⟩⟩,
        b', b_r, hbp, hβr, fun hEq ↦ hne hEq.symm⟩)
  let w : CohenCond (OmegaTwoIdx M) := r.union (bitFlipCond F p) hcompat
  have hwP : w.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hΩ₂).mpr ⟨w, rfl⟩
  have hbf_forces : PfaForces M (cohenPSet M) (cohenLeSet M) (bitFlipCond F p).toZFSet φ v xs := by
    rw [← (funext fun a ↦ bitFlipName_eq_of_hasSupport (hv a) hF_disj :
        (fun a ↦ bitFlipName F (v a)) = v),
      ← (funext fun i ↦ bitFlipName_eq_of_hasSupport (hxs i) hF_disj :
        (fun i ↦ bitFlipName F (xs i)) = xs)]
    exact (pfaForces_bitFlipName_iff hzf hΩ₂ F φ p v xs).mpr hp
  exact ⟨w.toZFSet, hwP, (pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mpr (CohenCond.union_le_left ..),
    PfaForces.mono hP hwP
      ((pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mpr (CohenCond.union_le_right ..)) hbf_forces⟩

private theorem forces_permLiftName_of_isSymmetricCond {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S₁ S₂ : Set (OmegaTwoIdx M)} {σ : ModelOmegaTwoPerm M}
    {p : CohenCond (OmegaTwoIdx M)} (hp : p.IsSymmetricCond σ.perm S₁ S₂)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → M) (xs : Fin n → ZFSet.{u}) (hxs : ∀ i, HasSupport S₁ (xs i))
    (hfor : PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) xs) :
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun i ↦ permLiftName σ.perm (xs i)) := by
  let hzf := hM.isZFModel; have hΩ₂ := modelOmegaTwo_mem_of_isZFCModel hM
  have hlift := (pfaForces_permLiftName_iff hzf hΩ₂ σ φ (p.restrict S₁)
    (fun a ↦ ZFSet.checkName ∅ (v a).1) xs).mpr
    (pfaForces_restrict_of_hasSupport' hM φ (fun a ↦ ZFSet.checkName ∅ (v a).1)
      (fun a ↦ hasSupport_checkName S₁ (v a).1) xs hxs hfor)
  have hpEq : CohenCond.permLiftCond σ.perm (p.restrict S₁) = p.restrict S₂ := hp
  rw [show (fun a ↦ permLiftName σ.perm (ZFSet.checkName ∅ (v a).1)) =
      (fun a ↦ ZFSet.checkName ∅ (v a).1) from funext fun a ↦ permLiftName_checkName σ.perm (v a).1,
    hpEq] at hlift
  exact PfaForces.mono (isZFForcingPoset_cohen hzf hΩ₂)
    ((mem_cohenPSet_iff hzf hΩ₂).mpr ⟨p, rfl⟩)
    ((pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mpr (p.restrict_le S₂)) hlift

/-- Unrestricted Symmetric Permutation Lemma: for arbitrary subsets
$S_1, S_2 \subseteq (\omega_2)^M$, if `σ : ModelOmegaTwoPerm M` is an involution with
$\sigma[S_1] = S_2$ and `p` is $(\sigma, S_1, S_2)$-symmetric, then for any formula `φ` with
ground-model parameters and names supported in `S₁`, `p` forces `φ(v̌, xs)` iff `p` forces
`φ(v̌, σ(xs))`. -/
theorem forces_iff_of_isSymmetricCond' {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S₁ S₂ : Set (OmegaTwoIdx M)} {σ : ModelOmegaTwoPerm M}
    (hσ : ∀ α, σ.perm (σ.perm α) = α) (hS : σ.perm '' S₁ = S₂)
    {p : CohenCond (OmegaTwoIdx M)} (hp : p.IsSymmetricCond σ.perm S₁ S₂)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → M) (xs : Fin n → ZFSet.{u}) (hxs : ∀ i, HasSupport S₁ (xs i)) :
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) xs ↔
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun i ↦ permLiftName σ.perm (xs i)) := by
  refine ⟨forces_permLiftName_of_isSymmetricCond hM hp φ v xs hxs, fun hfor ↦ ?_⟩
  have hback := forces_permLiftName_of_isSymmetricCond hM
    ((CohenCond.IsSymmetricCond.symm hσ).mp hp) φ v (fun i ↦ permLiftName σ.perm (xs i))
    (fun i ↦ hS ▸ hasSupport_permLiftName (hxs i) σ.perm) hfor
  have hinv : σ.perm.symm = σ.perm := Equiv.ext fun β ↦ σ.perm.injective (by simp [hσ β])
  have hxs_back : (fun i ↦ permLiftName σ.perm (permLiftName σ.perm (xs i))) = xs := by
    funext i; conv_lhs => arg 1; rw [← hinv]
    exact permLiftName_symm_left σ.perm (xs i)
  rwa [hxs_back] at hback

private theorem restrict_dom_union_spec {I : Type u} {p r : CohenCond I} (hrp : r ≤ p)
    (S : Set I) : r.restrict ((p.dom : Set I) ∪ S) ≤ p ∧
      (((r.restrict ((p.dom : Set I) ∪ S)).dom : Set I) \ (p.dom : Set I) ⊆ S) := by
  refine ⟨fun x hx ↦ CohenCond.mem_restrict_graph.mpr
    ⟨hrp hx, .inl (CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩)⟩, fun α ⟨hαq, hαp⟩ ↦ ?_⟩
  obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hαq
  exact (CohenCond.mem_restrict_graph.mp hb).2.resolve_left hαp

/-- Unrestricted small-domain decision from a given deciding extension: if `r ≤ p` forces
`y̌ = τ` and `HasSupport S τ` for an arbitrary subset `S : Set (OmegaTwoIdx M)`, then
`q := r.restrict (p.dom ∪ S)` satisfies `q ≤ p`, `dom(q) \ dom(p) ⊆ S`, and forces `y̌ = τ`. -/
theorem exists_decide_ground_small_dom' {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {τ : ZFSet.{u}} (hτ : HasSupport S τ) (y : ZFSet.{u})
    {p r : CohenCond (OmegaTwoIdx M)} (hrp : r ≤ p)
    (hr : ForcesEq (cohenPSet M) (cohenLeSet M) r.toZFSet (ZFSet.checkName ∅ y) τ) :
    ∃ q : CohenCond (OmegaTwoIdx M),
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesEq (cohenPSet M) (cohenLeSet M) q.toZFSet (ZFSet.checkName ∅ y) τ := by
  let S' : Set (OmegaTwoIdx M) := (p.dom : Set (OmegaTwoIdx M)) ∪ S
  obtain ⟨hle, hdiff⟩ := restrict_dom_union_spec hrp S
  refine ⟨r.restrict S', hle, hdiff, (pfa_equal (M := M) (v := Empty.elim)
    (t₁ := Term.var (.inr 0)) (t₂ := Term.var (.inr 1)) (xs := ![ZFSet.checkName ∅ y, τ])).mp <|
    pfaForces_restrict_of_hasSupport' hM (S₁ := S')
      (BoundedFormula.equal (Term.var (.inr 0)) (Term.var (.inr 1)))
      Empty.elim (fun a ↦ a.elim) ![ZFSet.checkName ∅ y, τ]
      (fun i ↦ Fin.cases (hasSupport_checkName S' y)
        (fun j ↦ Fin.cases (hasSupport_mono Set.subset_union_right hτ) (fun k ↦ Fin.elim0 k) j) i)
      ((pfa_equal (M := M) (v := Empty.elim) (t₁ := Term.var (.inr 0)) (t₂ := Term.var (.inr 1))
        (xs := ![ZFSet.checkName ∅ y, τ])).mpr hr)⟩

/-- Unrestricted small-domain decision for a pair in a generic function name: if `r ≤ p` forces
`⟨n, m⟩̌ ∈ hDot` and `HasSupport S hDot` for an arbitrary subset `S : Set (OmegaTwoIdx M)`, then
`q := r.restrict (p.dom ∪ S)` satisfies `q ≤ p`, `dom(q) \ dom(p) ⊆ S`, and forces
`⟨n, m⟩̌ ∈ hDot`. -/
theorem exists_decide_natFun_small_dom' {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {hDot : ZFSet.{u}} (hh : HasSupport S hDot) (n m : ℕ)
    {p r : CohenCond (OmegaTwoIdx M)} (hrp : r ≤ p)
    (hr : ForcesMem (cohenPSet M) (cohenLeSet M) r.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
      hDot) :
    ∃ q : CohenCond (OmegaTwoIdx M),
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesMem (cohenPSet M) (cohenLeSet M) q.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
        hDot := by
  let S' : Set (OmegaTwoIdx M) := (p.dom : Set (OmegaTwoIdx M)) ∪ S
  let pairCheck :=
    ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet)
  obtain ⟨hle, hdiff⟩ := restrict_dom_union_spec hrp S
  refine ⟨r.restrict S', hle, hdiff, (forces_mem (M := M) (v := Empty.elim)
    (ts := ![Term.var (.inr 0), Term.var (.inr 1)]) (xs := ![pairCheck, hDot])).mp <|
    pfaForces_restrict_of_hasSupport' hM (S₁ := S')
      (BoundedFormula.rel .mem ![Term.var (.inr 0), Term.var (.inr 1)])
      Empty.elim (fun a ↦ a.elim) ![pairCheck, hDot]
      (fun i ↦ Fin.cases (hasSupport_checkName S' _)
        (fun j ↦ Fin.cases (hasSupport_mono Set.subset_union_right hh) (fun k ↦ Fin.elim0 k) j) i)
      ((forces_mem (M := M) (v := Empty.elim) (ts := ![Term.var (.inr 0), Term.var (.inr 1)])
        (xs := ![pairCheck, hDot])).mpr hr)⟩

/-- Small-domain decision for check-name membership: if `τ` has support `S` and `p` forces
`τ ∈ X̌`, then there exist `q ≤ p` and `y ∈ X` with `dom(q) \ dom(p) ⊆ S` forcing `y̌ = τ`. -/
theorem exists_decide_checkName_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {τ X : ZFSet.{u}} (hτ : HasSupport S τ)
    {p : CohenCond (OmegaTwoIdx M)}
    (hp : ForcesMem (cohenPSet M) (cohenLeSet M) p.toZFSet τ (ZFSet.checkName ∅ X)) :
    ∃ q : CohenCond (OmegaTwoIdx M), ∃ y ∈ X,
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesEq (cohenPSet M) (cohenLeSet M) q.toZFSet (ZFSet.checkName ∅ y) τ := by
  let hzf := hM.isZFModel; have hΩ₂ := modelOmegaTwo_mem_of_isZFCModel hM
  obtain ⟨rZ, hrP, hrle, y, hyX, hEq⟩ := forcesMem_checkName_left (one := ∅) hp p.toZFSet
    ((mem_cohenPSet_iff hzf hΩ₂).mpr ⟨p, rfl⟩)
    ((pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mpr le_rfl)
  obtain ⟨r, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂).mp hrP
  obtain ⟨q, hqp, hdom, hqEq⟩ := exists_decide_ground_small_dom' hM hτ y
    ((pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mp hrle) hEq.symm
  exact ⟨q, y, hyX, hqp, hdom, hqEq⟩

/-- Small-Domain Decision Lemma for ground-model membership: if `τ` has support `S` and `p`
forces `τ ∈ X̌` for a ground-model set `X ∈ M`, then there exist `q ≤ p` and `y ∈ X` (hence
`y ∈ M`) with `dom(q) \ dom(p) ⊆ S` such that `q` forces `y̌ = τ`. -/
theorem exists_decide_groundMem_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {τ X : ZFSet.{u}} (hτ : HasSupport S τ) (hXM : X ∈ M)
    {p : CohenCond (OmegaTwoIdx M)}
    (hp : ForcesMem (cohenPSet M) (cohenLeSet M) p.toZFSet τ (ZFSet.checkName ∅ X)) :
    ∃ q : CohenCond (OmegaTwoIdx M), ∃ y ∈ X, y ∈ M ∧
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesEq (cohenPSet M) (cohenLeSet M) q.toZFSet (ZFSet.checkName ∅ y) τ := by
  obtain ⟨q, y, hyX, hqp, hdom, hqEq⟩ := exists_decide_checkName_small_dom hM hτ hp
  exact ⟨q, y, hyX, hM.isZFModel.isTransitiveClass.mem_of_mem hXM hyX, hqp, hdom, hqEq⟩

/-- Small-Domain Function Decision Lemma: if `hDot` has support `S` and densely below every
condition `hDot` maps `(n : Ordinal.{u}).toZFSet` to some `(m : Ordinal.{u}).toZFSet`, then for
every condition `p` there exist `q ≤ p` and `m : ℕ` with `dom(q) \ dom(p) ⊆ S` such that `q`
forces `⟨n, m⟩̌ ∈ hDot`. -/
theorem exists_decide_forcedNatFun_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {hDot : ZFSet.{u}} (hh : HasSupport S hDot)
    (p : CohenCond (OmegaTwoIdx M)) (n : ℕ)
    (hfun : ∀ p₀ : CohenCond (OmegaTwoIdx M), ∃ r : CohenCond (OmegaTwoIdx M), r ≤ p₀ ∧
      ∃ m : ℕ, ForcesMem (cohenPSet M) (cohenLeSet M) r.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet)) hDot) :
    ∃ q : CohenCond (OmegaTwoIdx M), ∃ m : ℕ,
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesMem (cohenPSet M) (cohenLeSet M) q.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
        hDot := by
  obtain ⟨r, hrp, m, hrMem⟩ := hfun p
  obtain ⟨q, hqp, hdom, hqMem⟩ := exists_decide_natFun_small_dom' hM hh n m hrp hrMem
  exact ⟨q, m, hqp, hdom, hqMem⟩

private theorem pfaForces_upairFormula_checkName_imp {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one r x y : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (honeM : one ∈ M) (hxM : x ∈ M) (hyM : y ∈ M) {k : ℕ} (a b u : Fin k)
    (xs : Fin k → ZFSet.{u}) (ha : xs a = ZFSet.checkName one x)
    (hb : xs b = ZFSet.checkName one y) (huM : xs u ∈ M)
    (hF : PfaForces M pSet leSet r (upairFormula a b u) Empty.elim xs) :
    ForcesEq pSet leSet r (xs u) (ZFSet.checkName one {x, y}) := by
  have hr : r ∈ pSet := hF.mem_pSet
  rw [upairFormula_def, pfa_inf_iff hP, pfa_inf_iff hP, pfa_bdMem, pfa_bdMem, pfa_all] at hF
  obtain ⟨⟨hmem_a, hmem_b⟩, _, hall⟩ := hF; simp only [evalSetTerm_var_inr, ha, hb] at hmem_a hmem_b
  rw [forcesEq_iff_forall_forcesMem hM.isTransitiveClass hP huM
    (hM.checkName_mem honeM (hM.isRudimentaryClosed.upair_mem hxM hyM)) hr]
  intro π hπM q hq hqr; refine ⟨fun hπu ↦ forcesMem_of_dense hP hq fun q' hq' hq'q ↦ ?_,
    fun hπxy ↦ forcesMem_of_dense hP hq fun q' hq' hq'q ↦ ?_⟩
  · have hstep := hall π hπM; simp only [pfa_imp, pfa_bdMem, pfa_sup_iff hP, Term.bdEqual,
      pfa_equal, evalSetTerm_var_inr, Fin.snoc_last, Fin.snoc_castSucc, ha, hb] at hstep
    obtain ⟨s, hs, hsq', hEqx | hEqy⟩ := (hstep.2 q hq hqr hπu).2 q' hq' hq'q
    · exact ⟨s, hs, hsq', ForcesMem.congr_left hP hEqx.symm
        ((forcesMem_checkName_iff hP hs).mpr (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
    · exact ⟨s, hs, hsq', ForcesMem.congr_left hP hEqy.symm ((forcesMem_checkName_iff hP hs).mpr
        (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))))⟩
  · obtain ⟨s, hs, hsq', w, hw, hEq⟩ := forcesMem_checkName_left hπxy q' hq' hq'q
    have hsr := hP.2.2.2.1 s hs q hq r hr (hP.2.2.2.1 s hs q' hq' q hq hsq' hq'q) hqr
    rcases ZFSet.mem_insert_iff.mp hw with rfl | hwy
    · exact ⟨s, hs, hsq', ForcesMem.congr_left hP hEq.symm (hmem_a.mono hP hs hsr)⟩
    · rw [ZFSet.mem_singleton.mp hwy] at hEq
      exact ⟨s, hs, hsq', ForcesMem.congr_left hP hEq.symm (hmem_b.mono hP hs hsr)⟩

private theorem pfaForces_pairMemFormula_checkName_imp {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one r x y : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (honeM : one ∈ M) (hxM : x ∈ M) (hyM : y ∈ M) {k : ℕ} (a b R : Fin k)
    (xs : Fin k → ZFSet.{u}) (ha : xs a = ZFSet.checkName one x)
    (hb : xs b = ZFSet.checkName one y)
    (hF : PfaForces M pSet leSet r (pairMemFormula a b R) Empty.elim xs) :
    ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
      ForcesMem pSet leSet s (ZFSet.checkName one (ZFSet.pair x y)) (xs R) := by
  have hr : r ∈ pSet := hF.mem_pSet; rw [pairMemFormula_def, pfa_ex_iff] at hF
  obtain ⟨r₁, hr₁, hr₁r, zName, hzM, hzF⟩ := hF.2 r hr (hP.2.2.1 r hr)
  rw [pfa_inf_iff hP, pfa_bdMem] at hzF; obtain ⟨hpairF, hzMem⟩ := hzF
  simp only [evalSetTerm_var_inr, Fin.snoc_last, Fin.snoc_castSucc] at hzMem
  rw [pairFormula_def, pfa_ex_iff] at hpairF
  obtain ⟨r₂, hr₂, hr₂r₁, uName, huM, huF⟩ := hpairF.2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  rw [pfa_ex_iff] at huF; obtain ⟨s, hs, hsr₂, vName, hvM, hvF⟩ := huF.2 r₂ hr₂ (hP.2.2.1 r₂ hr₂)
  rw [pfa_inf_iff hP, pfa_inf_iff hP] at hvF; obtain ⟨⟨huUp, hvUp⟩, hzUp⟩ := hvF
  have hEq_u := pfaForces_upairFormula_checkName_imp hM hP honeM hxM hxM _ _ _ _
    (by simp [ha]) (by simp [ha]) (by simpa using huM) huUp
  have hEq_v := pfaForces_upairFormula_checkName_imp hM hP honeM hxM hyM _ _ _ _
    (by simp [ha]) (by simp [hb]) (by simpa using hvM) hvUp
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq_u hEq_v
  let xs' : Fin (k + 3) → ZFSet.{u} := Fin.snoc
    (Fin.snoc (Fin.snoc xs zName) (ZFSet.checkName one {x, x})) (ZFSet.checkName one {x, y})
  have hzUp' : PfaForces M pSet leSet s
      (upairFormula (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
        (Fin.last k).castSucc.castSucc) Empty.elim xs' :=
    PfaForces.congr_eq hP (fun a ↦ a.elim) (fun i ↦ Fin.lastCases (by simpa [xs'] using hEq_v)
      (fun j ↦ Fin.lastCases (by simpa [xs'] using hEq_u)
        (fun _ ↦ by simp [xs', forcesEq_refl hP hs]) j) i) hzUp
  have hEq_z := pfaForces_upairFormula_checkName_imp hM hP honeM
    (hM.isRudimentaryClosed.upair_mem hxM hxM) (hM.isRudimentaryClosed.upair_mem hxM hyM) _ _ _ xs'
    (by simp [xs']) (by simp [xs']) (by simpa [xs'] using hzM) hzUp'
  simp only [xs', Fin.snoc_castSucc, Fin.snoc_last] at hEq_z
  have hxx : ({x, x} : ZFSet.{u}) = {x} := by ext w; simp
  have hpair : ({{x, x}, {x, y}} : ZFSet.{u}) = ZFSet.pair x y := by rw [hxx, ZFSet.pair]
  rw [hpair] at hEq_z; have hsr₁ := hP.2.2.2.1 s hs r₂ hr₂ r₁ hr₁ hsr₂ hr₂r₁
  exact ⟨s, hs, hP.2.2.2.1 s hs r₁ hr₁ r hr hsr₁ hr₁r,
    ForcesMem.congr_left hP hEq_z (hzMem.mono hP hs hsr₁)⟩

/-- Corollary of `exists_decide_forcedNatFun_small_dom` stated directly from first-order forcing
`∅ ⊩* funcFormula(ω̌, ω̌, hDot)`: if `hDot` has support `S` and `∅` forces that `hDot` is a
function $\omega \to \omega$, then for every `p` and `n : ℕ` there exist `q ≤ p` and `m : ℕ` with
`dom(q) \ dom(p) ⊆ S` forcing `⟨n, m⟩̌ ∈ hDot`. -/
theorem exists_decide_funcFormula_natFun_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {hDot : ZFSet.{u}} (hh : HasSupport S hDot)
    (hfunc : PfaForces M (cohenPSet M) (cohenLeSet M) ∅ (funcFormula 0 1 2) Empty.elim
      ![ZFSet.checkName ∅ Ordinal.omega0.toZFSet, ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot])
    (p : CohenCond (OmegaTwoIdx M)) (n : ℕ) :
    ∃ q : CohenCond (OmegaTwoIdx M), ∃ m : ℕ,
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesMem (cohenPSet M) (cohenLeSet M) q.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
        hDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hΩ₂ := modelOmegaTwo_mem_of_isZFCModel hM; have hP := isZFForcingPoset_cohen hzf hΩ₂
  have h0M : (∅ : ZFSet.{u}) ∈ M := hzf.isRudimentaryClosed.empty_mem
  refine exists_decide_forcedNatFun_small_dom hM hh p n fun p₀ ↦ ?_
  have hp₀P : p₀.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hΩ₂).mpr ⟨p₀, rfl⟩
  rw [funcFormula_def, pfa_inf_iff hP, pfa_inf_iff hP] at hfunc
  have htot := hfunc.1.2; rw [pfa_all] at htot
  have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  have hnM : (n : Ordinal.{u}).toZFSet ∈ M := htr.mem_of_mem hzf.omega0_toZFSet_mem hnω
  have hstep := htot.2 (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet) (hzf.checkName_mem h0M hnM)
  rw [pfa_imp] at hstep
  have hnMem : PfaForces M (cohenPSet M) (cohenLeSet M) p₀.toZFSet
      ((setVar (Fin.last 3)).bdMem (setVar (0 : Fin 3).castSucc)) Empty.elim
      (Fin.snoc ![ZFSet.checkName ∅ Ordinal.omega0.toZFSet,
        ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot]
        (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet)) := by
    rw [pfa_bdMem]; simpa using (forcesMem_checkName_iff hP hp₀P).mpr hnω
  have hex := hstep.2 p₀.toZFSet hp₀P (hP.2.2.2.2 p₀.toZFSet hp₀P) hnMem; rw [pfa_ex_iff] at hex
  obtain ⟨r₁Z, hr₁P, hr₁p₀, yName, _, hyF⟩ := hex.2 p₀.toZFSet hp₀P (hP.2.2.1 p₀.toZFSet hp₀P)
  rw [pfa_inf_iff hP, pfa_bdMem] at hyF; obtain ⟨hyω, hpairMem⟩ := hyF
  simp only [evalSetTerm_var_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hyω
  obtain ⟨r₂Z, hr₂P, hr₂r₁, ySet, hySetω, hEq_y⟩ :=
    forcesMem_checkName_left (one := ∅) hyω r₁Z hr₁P (hP.2.2.1 r₁Z hr₁P)
  obtain ⟨mOrd, hm_lt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hySetω
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hm_lt
  let xs₂ : Fin 5 → ZFSet.{u} := Fin.snoc
    (Fin.snoc ![ZFSet.checkName ∅ Ordinal.omega0.toZFSet,
      ZFSet.checkName ∅ Ordinal.omega0.toZFSet, hDot]
      (ZFSet.checkName ∅ (n : Ordinal.{u}).toZFSet))
    (ZFSet.checkName ∅ (m : Ordinal.{u}).toZFSet)
  have hpairMem₂ : PfaForces M (cohenPSet M) (cohenLeSet M) r₂Z
      (pairMemFormula (Fin.last 3).castSucc (Fin.last 4) (2 : Fin 3).castSucc.castSucc)
      Empty.elim xs₂ :=
    PfaForces.congr_eq hP (fun a ↦ a.elim) (fun i ↦ Fin.lastCases (by simpa [xs₂] using hEq_y)
      (fun j ↦ by dsimp only [xs₂]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact forcesEq_refl hP hr₂P) i) (hpairMem.mono hP hr₂P hr₂r₁)
  obtain ⟨rZ, hrP, hrr₂, hrPairMem⟩ := pfaForces_pairMemFormula_checkName_imp hzf hP h0M hnM
    (htr.mem_of_mem hzf.omega0_toZFSet_mem hySetω) _ _ _ xs₂ (by simp [xs₂]) (by simp [xs₂])
    hpairMem₂
  simp only [xs₂, Fin.snoc_castSucc, Matrix.cons_val] at hrPairMem
  have hrr₁ := hP.2.2.2.1 rZ hrP r₂Z hr₂P r₁Z hr₁P hrr₂ hr₂r₁
  obtain ⟨r, rfl⟩ := (mem_cohenPSet_iff hzf hΩ₂).mp hrP
  exact ⟨r, (pair_toZFSet_mem_cohenLeSet_iff hzf hΩ₂).mp
    (hP.2.2.2.1 r.toZFSet hrP r₁Z hr₁P p₀.toZFSet hp₀P hrr₁ hr₁p₀), m, hrPairMem⟩

end UnrestrictedSymmetricAndSmallDomain

end Papers.arxiv_2412_11191

end
