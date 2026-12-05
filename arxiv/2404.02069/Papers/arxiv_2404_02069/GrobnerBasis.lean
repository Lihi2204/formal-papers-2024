module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Levin, "Multivariate
   Bernstein-type Polynomials of Finitely Generated D-Modules", arXiv:2404.02069,
   https://arxiv.org/abs/2404.02069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_02069/README.md.
-/

public import Papers.arxiv_2404_02069.FreeModule
public import Mathlib.Logic.Relation

/-!
# Multi-Reduction, Division Algorithm, S-Polynomials, and Generalized Buchberger Criterion

Formalizes §3 (`main.tex:333–420`) of `arXiv:2404.02069`: multi-reduction (`MultiReduceOneStep`,
`MultiReduceStep`, `MultiReduce`), termination and Algorithm 1 (`multiReduceAlgFrom`,
`multiReduceAlg`), S-polynomials (`sPoly`), Propositions 3.6–3.7 (`prop_3_6_i`, `prop_3_6_ii`,
`prop_3_7`, `isMultiGrobnerBasis_of_sPoly_desc`), and Example 3.8.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra

section MultiReduction

section
variable (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
  (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))

/-- One-step `(<_k, S)`-reduction of `f` to `h` modulo `g` (`main.tex:333–335`). -/
def MultiReduceOneStep (f g h : FreeWeyl K σ m) : Prop :=
  ∃ (hf : f ≠ 0) (hg : g ≠ 0), ∃ w ∈ termSupport K f, termDivides (leader K part k hg) w ∧
    let θ := termQuo w (leader K part k hg)
    h = f - (termCoeff K f w * (leadingCoeff K part k hg)⁻¹) • ((universalPbwBasis K σ θ) • g) ∧
    ∀ i ∈ S, monBlockOrder part i θ + termBlockOrder part i (leader K part i hg) ≤
      termBlockOrder part i (leader K part i hf)
/-- Definitional formula for `MultiReduceOneStep`. -/
theorem multiReduceOneStep_def (f g h : FreeWeyl K σ m) :
    MultiReduceOneStep K part k S f g h =
      (∃ (hf : f ≠ 0) (hg : g ≠ 0), ∃ w ∈ termSupport K f, termDivides (leader K part k hg) w ∧
        let θ := termQuo w (leader K part k hg)
        h = f - (termCoeff K f w * (leadingCoeff K part k hg)⁻¹) •
          ((universalPbwBasis K σ θ) • g) ∧
        ∀ i ∈ S, monBlockOrder part i θ + termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf)) := by rfl
/-- Unfolding equivalence for `MultiReduceOneStep`. -/
@[simp, grind =] theorem multiReduceOneStep_iff (f g h : FreeWeyl K σ m) :
    MultiReduceOneStep K part k S f g h ↔
      ∃ (hf : f ≠ 0) (hg : g ≠ 0), ∃ w ∈ termSupport K f, termDivides (leader K part k hg) w ∧
        let θ := termQuo w (leader K part k hg)
        h = f - (termCoeff K f w * (leadingCoeff K part k hg)⁻¹) •
          ((universalPbwBasis K σ θ) • g) ∧
        ∀ i ∈ S, monBlockOrder part i θ + termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf) := by rfl

/-- One-step `(<_k, S)`-reduction modulo a set `G` (`main.tex:337`). -/
def MultiReduceStep (G : Set (FreeWeyl K σ m)) (f h : FreeWeyl K σ m) : Prop :=
  ∃ g ∈ G, MultiReduceOneStep K part k S f g h
/-- Definitional formula for `MultiReduceStep`. -/
theorem multiReduceStep_def (G : Set (FreeWeyl K σ m)) (f h : FreeWeyl K σ m) :
    MultiReduceStep K part k S G f h = (∃ g ∈ G, MultiReduceOneStep K part k S f g h) := by rfl
/-- Unfolding equivalence for `MultiReduceStep`. -/
@[simp, grind =] theorem multiReduceStep_iff (G : Set (FreeWeyl K σ m)) (f h : FreeWeyl K σ m) :
    MultiReduceStep K part k S G f h ↔ ∃ g ∈ G, MultiReduceOneStep K part k S f g h := by rfl

/-- Multi-step `(<_k, S)`-reduction `f →^G h` (`main.tex:337–340`). -/
def MultiReduce (G : Set (FreeWeyl K σ m)) : FreeWeyl K σ m → FreeWeyl K σ m → Prop :=
  Relation.ReflTransGen (MultiReduceStep K part k S G)
/-- Definitional formula for `MultiReduce`. -/
theorem multiReduce_def (G : Set (FreeWeyl K σ m)) :
    MultiReduce K part k S G = Relation.ReflTransGen (MultiReduceStep K part k S G) := by rfl
/-- Unfolding equivalence for `MultiReduce`. -/
@[simp, grind =] theorem multiReduce_iff (G : Set (FreeWeyl K σ m)) (f h : FreeWeyl K σ m) :
    MultiReduce K part k S G f h ↔
      Relation.ReflTransGen (MultiReduceStep K part k S G) f h := by rfl

/-- Reflexivity of `MultiReduce`. -/
theorem multiReduce_refl (G : Set (FreeWeyl K σ m)) (f : FreeWeyl K σ m) :
    MultiReduce K part k S G f f := Relation.ReflTransGen.refl
/-- Any nonzero `g ∈ G` reduces to `0` modulo `G` in one step. -/
theorem multiReduce_self_zero {G : Set (FreeWeyl K σ m)} {g : FreeWeyl K σ m}
    (hgG : g ∈ G) (hg : g ≠ 0) : MultiReduce K part k S G g 0 := by
  have hq : termQuo (leader K part k hg) (leader K part k hg) = 0 := by
    rw [← termQuo_termMulMon 0 (leader K part k hg), zero_termMulMon]
  refine Relation.ReflTransGen.single ⟨g, hgG, hg, hg, leader K part k hg,
    leader_mem_termSupport part k hg, termDivides_refl _, ?_, fun i _ ↦ ?_⟩
  · simp [hq, ← leadingCoeff_def, mul_inv_cancel₀ (leadingCoeff_ne_zero K part k hg)]
  · rw [hq, monBlockOrder_zero, zero_add]
end

section
variable {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
  {part : σ → Fin p} {k : Fin p}

/-- Transitivity of `MultiReduce`. -/
theorem multiReduce_trans {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f b h : FreeWeyl K σ m} (h₁ : MultiReduce K part k S G f b)
    (h₂ : MultiReduce K part k S G b h) : MultiReduce K part k S G f h :=
  Relation.ReflTransGen.trans h₁ h₂
/-- Prepending a `MultiReduceStep` to a `MultiReduce`. -/
theorem multiReduce_head {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f b h : FreeWeyl K σ m} (h₁ : MultiReduceStep K part k S G f b)
    (h₂ : MultiReduce K part k S G b h) : MultiReduce K part k S G f h :=
  Relation.ReflTransGen.head h₁ h₂
/-- Appending a `MultiReduceStep` to a `MultiReduce`. -/
theorem multiReduce_tail {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f b h : FreeWeyl K σ m} (h₁ : MultiReduce K part k S G f b)
    (h₂ : MultiReduceStep K part k S G b h) : MultiReduce K part k S G f h :=
  Relation.ReflTransGen.tail h₁ h₂
/-- A single `MultiReduceOneStep` yields a `MultiReduce`. -/
theorem multiReduce_of_oneStep {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f g h : FreeWeyl K σ m} (hg : g ∈ G) (hstep : MultiReduceOneStep K part k S f g h) :
    MultiReduce K part k S G f h := Relation.ReflTransGen.single ⟨g, hg, hstep⟩
/-- Nothing reduces from `0` except `0`. -/
theorem multiReduce_zero_left {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {h : FreeWeyl K σ m} (hred : MultiReduce K part k S G 0 h) : h = 0 := by
  rcases Relation.ReflTransGen.cases_head ((multiReduce_iff K part k S G 0 h).mp hred) with
    rfl | ⟨_, ⟨_, _, h0, _⟩, _⟩ <;> [rfl; exact absurd rfl h0]
/-- Monotonicity of `MultiReduce` in the reducer set `G`. -/
theorem multiReduce_mono_set {S : Finset (Fin p)} {G G' : Set (FreeWeyl K σ m)}
    (hGG' : G ⊆ G') {f h : FreeWeyl K σ m} (hred : MultiReduce K part k S G f h) :
    MultiReduce K part k S G' f h :=
  Relation.ReflTransGen.mono (fun _ _ ⟨g, hg, hs⟩ ↦ ⟨g, hGG' hg, hs⟩) f h
    ((multiReduce_iff K part k S G f h).mp hred)
/-- Monotonicity of `MultiReduce` in the side-order set `S`. -/
theorem multiReduce_mono_finset {S' S : Finset (Fin p)} (hS : S' ⊆ S)
    {G : Set (FreeWeyl K σ m)} {f h : FreeWeyl K σ m} (hred : MultiReduce K part k S G f h) :
    MultiReduce K part k S' G f h :=
  Relation.ReflTransGen.mono (fun _ _ ⟨g, hg, hf, hgn, w, hw, hd, heq, hord⟩ ↦
      ⟨g, hg, hf, hgn, w, hw, hd, heq, fun i hi ↦ hord i (hS hi)⟩)
    f h ((multiReduce_iff K part k S G f h).mp hred)
/-- Nonzero scalar multiplication preserves `MultiReduceOneStep`. -/
theorem multiReduceOneStep_smul {S : Finset (Fin p)} {f g h : FreeWeyl K σ m}
    {c : K} (hc : c ≠ 0) (hstep : MultiReduceOneStep K part k S f g h) :
    MultiReduceOneStep K part k S (c • f) g (c • h) := by
  rcases hstep with ⟨hf, hg, w, hw, hdiv, heq, hS⟩
  refine ⟨smul_ne_zero hc hf, hg, w, (termSupport_smul_of_ne_zero K hc f).symm ▸ hw, hdiv, ?_,
    fun i hi ↦ by rw [leader_smul_of_ne_zero part i hc hf]; exact hS i hi⟩
  rw [heq, smul_sub, termCoeff_smul]; simp only [smul_smul, mul_assoc]
/-- Nonzero scalar multiplication preserves `MultiReduce`. -/
theorem multiReduce_smul {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f h : FreeWeyl K σ m} {c : K} (hc : c ≠ 0) (hred : MultiReduce K part k S G f h) :
    MultiReduce K part k S G (c • f) (c • h) :=
  ((multiReduce_iff K part k S G f h).mp hred).head_induction_on Relation.ReflTransGen.refl
    fun ⟨g, hg, hs⟩ _ ih ↦ Relation.ReflTransGen.head ⟨g, hg, multiReduceOneStep_smul hc hs⟩ ih
/-- One-step reduction keeps `f - h` in `Submodule.span (WeylAlgebra K σ) {g}`. -/
theorem multiReduceOneStep_sub_mem_span {S : Finset (Fin p)} {f g h : FreeWeyl K σ m}
    (hstep : MultiReduceOneStep K part k S f g h) :
    f - h ∈ Submodule.span (WeylAlgebra K σ) {g} := by
  rcases hstep with ⟨_, _, w, _, _, heq, _⟩; rw [heq, sub_sub_cancel, ← smul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton g))
/-- Multi-step reduction keeps `f - h` in `Submodule.span (WeylAlgebra K σ) G`. -/
theorem multiReduce_sub_mem_span {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f h : FreeWeyl K σ m} (hred : MultiReduce K part k S G f h) :
    f - h ∈ Submodule.span (WeylAlgebra K σ) G := by
  refine ((multiReduce_iff K part k S G f h).mp hred).head_induction_on (by simp)
    fun {a b} ⟨g, hgG, hstep⟩ _ ih ↦ ?_
  simpa [sub_add_sub_cancel] using Submodule.add_mem _
    (Submodule.span_mono (Set.singleton_subset_iff.mpr hgG)
      (multiReduceOneStep_sub_mem_span hstep)) ih
/-- When `G ⊆ N` and `MultiReduce K part k S G f h`, `f ∈ N ↔ h ∈ N`. -/
theorem mem_iff_of_multiReduce {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)} (hGN : G ⊆ N)
    {f h : FreeWeyl K σ m} (hred : MultiReduce K part k S G f h) : f ∈ N ↔ h ∈ N :=
  have hsub : f - h ∈ N := Submodule.span_le.mpr hGN (multiReduce_sub_mem_span hred)
  ⟨fun hf ↦ by simpa using N.sub_mem hf hsub, fun hh ↦ by simpa using N.add_mem hsub hh⟩

private lemma termLT_or_eq_trans {a b c : Term σ m}
    (h1 : termLT part k a b ∨ a = b) (h2 : termLT part k b c ∨ b = c) :
    termLT part k a c ∨ a = c := by
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl <;>
    [exact Or.inl (termLT_trans h1 h2); exact Or.inl h1; exact Or.inl h2; exact Or.inr rfl]

private lemma multiReduceOneStep_support_props {S : Finset (Fin p)} {f g h : FreeWeyl K σ m}
    (hstep : MultiReduceOneStep K part k S f g h) :
    ∃ (hf : f ≠ 0) (w : Term σ m), w ∈ termSupport K f ∧ w ∉ termSupport K h ∧
      (∀ v, termLT part k w v → (v ∈ termSupport K h ↔ v ∈ termSupport K f)) ∧
      (∀ v ∈ termSupport K h, termLT part k v (leader K part k hf) ∨
        v = leader K part k hf) ∧
      (∀ v ∈ termSupport K h, ∀ i ∈ S,
        termBlockOrder part i v ≤ termBlockOrder part i (leader K part i hf)) := by
  rcases hstep with ⟨hf, hg, w, hw, hdiv, heq, hS⟩
  let θ := termQuo w (leader K part k hg)
  let q := (termCoeff K f w * (leadingCoeff K part k hg)⁻¹) • ((universalPbwBasis K σ θ) • g)
  have hqw : termMulMon θ (leader K part k hg) = w := termMulMon_termQuo hdiv
  have hq_bd : ∀ v ∈ termSupport K q, (termLT part k v w ∨ v = w) ∧
      ∀ i ∈ S, termBlockOrder part i v ≤ termBlockOrder part i (leader K part i hf) :=
    fun v hv ↦ by
      obtain ⟨hk, hi⟩ := termSupport_pbwBasis_smul_bound part k θ hg v
        (termSupport_smul_subset K _ _ hv)
      exact ⟨by rwa [hqw] at hk, fun i hiS ↦ (hi i).trans (hS i hiS)⟩
  have hcw : termCoeff K q w = termCoeff K f w := by
    dsimp only [q]; rw [termCoeff_smul, ← hqw, termCoeff_pbwBasis_smul_leader, mul_assoc,
      inv_mul_cancel₀ (leadingCoeff_ne_zero K part k hg), mul_one]
  refine ⟨hf, w, hw, fun hm ↦ (mem_termSupport_iff K).mp hm (by rw [heq, termCoeff_sub, hcw,
    sub_self]), fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv i hiS ↦ ?_⟩
  · have hvq : termCoeff K q v = 0 := by_contra fun hnz ↦ by
      rcases (hq_bd v ((mem_termSupport_iff K).mpr hnz)).1 with hlt | rfl
      · exact termLT_irrefl part k w (termLT_trans hv hlt)
      · exact termLT_irrefl part k v hv
    rw [mem_termSupport_iff, mem_termSupport_iff, heq, termCoeff_sub, hvq, sub_zero]
  · rw [heq] at hv; rcases mem_termSupport_sub_subset K hv with hvf | hvq
    · exact termLT_or_eq_leader_of_mem part k hf hvf
    · exact termLT_or_eq_trans (hq_bd v hvq).1 (termLT_or_eq_leader_of_mem part k hf hw)
  · rw [heq] at hv; rcases mem_termSupport_sub_subset K hv with hvf | hvq
    · exact termBlockOrder_le_leader_of_mem part i hf hvf
    · exact (hq_bd v hvq).2 i hiS

/-- One-step reduction does not increase `leader K part k` or `termBlockOrder` on `S`. -/
theorem termBlockOrder_leader_le_of_multiReduceOneStep {S : Finset (Fin p)}
    {f g h : FreeWeyl K σ m} (hstep : MultiReduceOneStep K part k S f g h) (hh : h ≠ 0) :
    ∃ hf : f ≠ 0, (termLT part k (leader K part k hh) (leader K part k hf) ∨
        leader K part k hh = leader K part k hf) ∧
      ∀ i ∈ S, termBlockOrder part i (leader K part i hh) ≤
        termBlockOrder part i (leader K part i hf) :=
  let ⟨hf, _, _, _, _, hk, hS⟩ := multiReduceOneStep_support_props hstep
  ⟨hf, hk _ (leader_mem_termSupport part k hh),
    fun i hiS ↦ hS _ (leader_mem_termSupport part i hh) i hiS⟩

/-- Multi-step reduction does not increase `leader K part k` or `termBlockOrder` on `S`. -/
theorem termBlockOrder_leader_le_of_multiReduce {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f h : FreeWeyl K σ m} (hred : MultiReduce K part k S G f h) (hh : h ≠ 0) :
    ∃ hf : f ≠ 0, (termLT part k (leader K part k hh) (leader K part k hf) ∨
        leader K part k hh = leader K part k hf) ∧
      ∀ i ∈ S, termBlockOrder part i (leader K part i hh) ≤
        termBlockOrder part i (leader K part i hf) := by
  refine ((multiReduce_iff K part k S G f h).mp hred).head_induction_on
    (fun hne ↦ ⟨hne, Or.inr rfl, fun _ _ ↦ le_rfl⟩) ?_ hh
  rintro a b ⟨g, _, hstep⟩ _ ih hne
  obtain ⟨hb, hbk, hbS⟩ := ih hne
  obtain ⟨ha, hak, haS⟩ := termBlockOrder_leader_le_of_multiReduceOneStep hstep hb
  exact ⟨ha, termLT_or_eq_trans hbk hak, fun i hiS ↦ (hbS i hiS).trans (haS i hiS)⟩

/-- **Admissible representation extraction** (`f - h` as bounded PBW `List` sum). -/
theorem exists_rep_of_multiReduce {S : Finset (Fin p)} {G : Set (FreeWeyl K σ m)}
    {f h : FreeWeyl K σ m} (hf : f ≠ 0) (hred : MultiReduce K part k S G f h) :
    ∃ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      f - h = (L.map fun t ↦ t.1 • ((universalPbwBasis K σ t.2.1) • t.2.2)).sum ∧
      ∀ t ∈ L, t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ ∃ (hg : t.2.2 ≠ 0),
        (termLT part k (termMulMon t.2.1 (leader K part k hg)) (leader K part k hf) ∨
          termMulMon t.2.1 (leader K part k hg) = leader K part k hf) ∧
        ∀ i ∈ S, monBlockOrder part i t.2.1 + termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf) := by
  refine ((multiReduce_iff K part k S G f h).mp hred).head_induction_on
    (fun _ ↦ ⟨[], by simp, fun _ hm ↦ by simp at hm⟩) ?_ hf
  rintro a b ⟨g, hgG, hstep⟩ hrest ih ha
  rcases hstep with ⟨_, hg, w, hw, hdiv, heq, hS⟩
  let θ := termQuo w (leader K part k hg); let c := termCoeff K a w * (leadingCoeff K part k hg)⁻¹
  have hab : a - b = c • ((universalPbwBasis K σ θ) • g) := by rw [heq, sub_sub_cancel]
  have hhead : c ≠ 0 ∧ g ∈ G ∧ ∃ (hg0 : g ≠ 0),
      (termLT part k (termMulMon θ (leader K part k hg0)) (leader K part k ha) ∨
        termMulMon θ (leader K part k hg0) = leader K part k ha) ∧
      ∀ i ∈ S, monBlockOrder part i θ + termBlockOrder part i (leader K part i hg0) ≤
        termBlockOrder part i (leader K part i ha) :=
    ⟨mul_ne_zero ((mem_termSupport_iff K).mp hw) (inv_ne_zero (leadingCoeff_ne_zero K part k hg)),
      hgG, hg, termMulMon_termQuo hdiv ▸ termLT_or_eq_leader_of_mem part k ha hw, hS⟩
  by_cases hb : b = 0
  · subst hb; obtain rfl := multiReduce_zero_left ((multiReduce_iff K part k S G 0 h).mpr hrest)
    exact ⟨[(c, θ, g)], by simpa [sub_zero] using hab, fun t ht ↦ by
      simp only [List.mem_singleton] at ht; subst ht; exact hhead⟩
  · obtain ⟨L, hL_sum, hL_prop⟩ := ih hb
    obtain ⟨_, hk, hS_ab⟩ := termBlockOrder_leader_le_of_multiReduceOneStep
      ⟨ha, hg, w, hw, hdiv, heq, hS⟩ hb
    refine ⟨(c, θ, g) :: L, by rw [List.map_cons, List.sum_cons, ← hL_sum, ← hab,
      sub_add_sub_cancel], fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | htL
    · exact hhead
    · obtain ⟨htc, htG, htg, htk, htS⟩ := hL_prop t htL
      exact ⟨htc, htG, htg, termLT_or_eq_trans htk hk,
        fun i hiS ↦ (htS i hiS).trans (hS_ab i hiS)⟩
end

/-- `MultiReduce ... (-f) 0 ↔ MultiReduce ... f 0`. -/
theorem multiReduce_neg_zero_iff (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (G : Set (FreeWeyl K σ m)) (f : FreeWeyl K σ m) :
    MultiReduce K part k S G (-f) 0 ↔ MultiReduce K part k S G f 0 :=
  have hn : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  ⟨fun h ↦ by simpa using multiReduce_smul hn h, fun h ↦ by simpa using multiReduce_smul hn h⟩

end MultiReduction

section TerminationAndAlgorithm

/-- Order on finite sets of terms induced by a strict total order `lt` (`main.tex:344`). -/
def finsetLT {α : Type*} (lt : α → α → Prop) (A B : Finset α) : Prop :=
  ∃ z ∈ B, z ∉ A ∧ ∀ v, lt z v → (v ∈ A ↔ v ∈ B)
/-- Definitional formula for `finsetLT`. -/
theorem finsetLT_def {α : Type*} (lt : α → α → Prop) (A B : Finset α) :
    finsetLT lt A B = (∃ z ∈ B, z ∉ A ∧ ∀ v, lt z v → (v ∈ A ↔ v ∈ B)) := by rfl
/-- Unfolding equivalence for `finsetLT`. -/
@[simp, grind =] theorem finsetLT_iff {α : Type*} (lt : α → α → Prop) (A B : Finset α) :
    finsetLT lt A B ↔ ∃ z ∈ B, z ∉ A ∧ ∀ v, lt z v → (v ∈ A ↔ v ∈ B) := by rfl

private lemma finset_max_of_sto {α : Type*} (lt : α → α → Prop)
    (htrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) (S : Finset α) (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ w ∈ S, lt w z ∨ w = z := by
  classical induction S using Finset.induction with
  | empty => simp at hS
  | @insert a S' _ ih =>
    rcases S'.eq_empty_or_nonempty with rfl | hS'
    · exact ⟨a, Finset.mem_singleton_self a, fun w hw ↦ Or.inr (Finset.mem_singleton.mp hw)⟩
    · obtain ⟨u, huS, hmu⟩ := ih hS'
      rcases htri a u with hlt | rfl | hgt
      · refine ⟨u, Finset.mem_insert_of_mem huS, fun w hw ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS <;> [exact Or.inl hlt; exact hmu w hwS]
      · refine ⟨a, Finset.mem_insert_of_mem huS, fun w hw ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS <;> [exact Or.inr rfl; exact hmu w hwS]
      · refine ⟨a, Finset.mem_insert_self a S', fun w hw ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS <;> [exact Or.inr rfl;
          rcases hmu w hwS with hwu | rfl <;> [exact Or.inl (htrans hwu hgt); exact Or.inl hgt]]

private lemma wellFounded_finsetLT {α : Type*} {lt : α → α → Prop}
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (htri : ∀ a b, lt a b ∨ a = b ∨ lt b a) (hwf : WellFounded lt) :
    WellFounded (finsetLT lt) := by
  classical
  have hacc0 : Acc (finsetLT lt) ∅ :=
    Acc.intro ∅ fun _ h ↦ by obtain ⟨_, hz, _⟩ := (finsetLT_iff _ _ _).mp h; simp at hz
  have h_ins : ∀ m, (∀ A, (∀ x ∈ A, lt x m) → Acc (finsetLT lt) A) →
      ∀ D, (∀ x ∈ D, lt x m) → Acc (finsetLT lt) D → Acc (finsetLT lt) (insert m D) := by
    intro m hbm D hDm hD; induction hD with
    | intro D _ ih =>
      refine Acc.intro (insert m D) fun C hC ↦ ?_
      obtain ⟨u, huB, huC, huv⟩ := (finsetLT_iff _ _ _).mp hC
      have hC_le : ∀ x ∈ C, lt x m ∨ x = m := fun x hxC ↦ by
        rcases htri x m with hlt | rfl | hgt
        · exact Or.inl hlt
        · exact Or.inr rfl
        · have hux : lt u x := by
            rcases Finset.mem_insert.mp huB with rfl | huD <;>
              [exact hgt; exact htrans (hDm u huD) hgt]
          rcases Finset.mem_insert.mp ((huv x hux).mp hxC) with rfl | hxD <;>
            [exact absurd hgt (hirr x); exact absurd (htrans hgt (hDm x hxD)) (hirr m)]
      by_cases hum : u = m
      · exact hbm C fun x hxC ↦ (hC_le x hxC).resolve_right fun h ↦ huC (hum ▸ h ▸ hxC)
      · have huD : u ∈ D := (Finset.mem_insert.mp huB).resolve_left hum
        have hmC : m ∈ C := (huv m (hDm u huD)).mpr (Finset.mem_insert_self m D)
        rw [← Finset.insert_erase hmC]
        refine ih (C.erase m) ⟨u, huD, fun h ↦ huC (Finset.mem_erase.mp h).2, fun v hv ↦ ?_⟩
          fun x hx ↦ (hC_le x (Finset.mem_erase.mp hx).2).resolve_right
            (Finset.mem_erase.mp hx).1
        by_cases hvm : v = m
        · subst hvm; exact ⟨fun h ↦ (Finset.notMem_erase _ _ h).elim,
            fun h ↦ absurd (hDm _ h) (hirr _)⟩
        · simp [Finset.mem_erase, hvm, huv v hv]
  have hstep : ∀ B : Finset α, B.Nonempty → ∃ m ∈ B, ∀ x ∈ B.erase m, lt x m := fun B hB ↦
    let ⟨m, hmB, hmmax⟩ := finset_max_of_sto lt htrans htri B hB
    ⟨m, hmB, fun x hx ↦ (hmmax x (Finset.mem_erase.mp hx).2).resolve_right
      (Finset.mem_erase.mp hx).1⟩
  have h_below : ∀ m A, (∀ x ∈ A, lt x m) → Acc (finsetLT lt) A := by
    intro m; induction m using hwf.induction with
    | h m ih =>
      intro A hAm; rcases A.eq_empty_or_nonempty with rfl | hA
      · exact hacc0
      · obtain ⟨y, hyA, hlt⟩ := hstep A hA
        exact Finset.insert_erase hyA ▸ h_ins y (ih y (hAm y hyA)) (A.erase y) hlt
          (ih y (hAm y hyA) _ hlt)
  exact ⟨fun B ↦ B.eq_empty_or_nonempty.elim (fun h ↦ h ▸ hacc0) fun hB ↦
    let ⟨m, hmB, hlt⟩ := hstep B hB
    Finset.insert_erase hmB ▸ h_ins m (h_below m) (B.erase m) hlt (h_below m _ hlt)⟩

/-- Every `MultiReduceOneStep` strictly decreases `termSupport K` in `finsetLT`. -/
theorem termSupport_finsetLT_of_multiReduceOneStep {K σ : Type*} {p m : ℕ} [Field K]
    [Fintype σ] [LinearOrder σ] {part : σ → Fin p} {k : Fin p} {S : Finset (Fin p)}
    {f g h : FreeWeyl K σ m} (hstep : MultiReduceOneStep K part k S f g h) :
    finsetLT (termLT part k) (termSupport K h) (termSupport K f) :=
  let ⟨_, w, hw, hw_not, h_above, _, _⟩ := multiReduceOneStep_support_props hstep
  ⟨w, hw, hw_not, h_above⟩

private abbrev AlgRes (K : Type*) {σ : Type*} {p m r : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (g : Fin r → FreeWeyl K σ m) (f : FreeWeyl K σ m) : Type _ :=
  {res : FreeWeyl K σ m × (Fin r → WeylAlgebra K σ) //
    res.1 = f - ∑ i : Fin r, res.2 i • g i ∧ MultiReduce K part k S (Set.range g) f res.1 ∧
    IsMultiReducedSet K part k S res.1 (Set.range g)}

private noncomputable def multiReduceAlgFromAux {K σ : Type*} {p m r : ℕ} [Field K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (g : Fin r → FreeWeyl K σ m) (hg : ∀ i, g i ≠ 0) (f : FreeWeyl K σ m) :
    AlgRes K part k S g f := by
  classical
  let wf_supp : WellFounded (fun a b : FreeWeyl K σ m ↦
      finsetLT (termLT part k) (termSupport K a) (termSupport K b)) :=
    InvImage.wf (termSupport K) (wellFounded_finsetLT (termLT_irrefl part k)
      termLT_trans (termLT_trichotomous part k) (wellFoundedLT_termLT part k))
  refine wf_supp.fix (C := AlgRes K part k S g) (fun f ih ↦ ?_) f
  by_cases hred : IsMultiReducedSet K part k S f (Set.range g)
  · exact ⟨(f, 0), by simp, multiReduce_refl K part k S (Set.range g) f, hred⟩
  · have hex : ∃ (i : Fin r) (hf : f ≠ 0) (w : Term σ m),
        w ∈ termSupport K f ∧ termDivides (leader K part k (hg i)) w ∧
        ∀ j ∈ S, monBlockOrder part j (termQuo w (leader K part k (hg i))) +
          termBlockOrder part j (leader K part j (hg i)) ≤
          termBlockOrder part j (leader K part j hf) := by
      by_contra hnot; apply hred; rw [isMultiReducedSet_iff]
      rintro _ ⟨i, rfl⟩; rw [isMultiReducedFor_iff]
      intro _ hf w hw hdiv; by_contra hlt; push Not at hlt
      exact hnot ⟨i, hf, w, hw, by simpa using hdiv, fun j hj ↦ hlt j hj⟩
    let i := Classical.choose hex; let hf : f ≠ 0 := Classical.choose (Classical.choose_spec hex)
    let w := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    obtain ⟨hw, hdiv, hS⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    let θ := termQuo w (leader K part k (hg i))
    let c := termCoeff K f w * (leadingCoeff K part k (hg i))⁻¹
    let f' := f - c • ((universalPbwBasis K σ θ) • g i)
    have hstep : MultiReduceOneStep K part k S f (g i) f' := ⟨hf, hg i, w, hw, hdiv, rfl, hS⟩
    let res := ih f' (termSupport_finsetLT_of_multiReduceOneStep hstep)
    let Q : Fin r → WeylAlgebra K σ :=
      fun j ↦ res.1.2 j + if j = i then c • universalPbwBasis K σ θ else 0
    refine ⟨(res.1.1, Q), ?_, multiReduce_head ⟨g i, Set.mem_range_self i, hstep⟩ res.2.2.1,
      res.2.2.2⟩
    have hsum : ∑ j : Fin r, Q j • g j =
        (∑ j : Fin r, res.1.2 j • g j) + (c • universalPbwBasis K σ θ) • g i := by
      simp only [Q, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    dsimp only; rw [res.2.1, hsum, smul_assoc]; dsimp only [f']; abel

section
variable (K : Type*) {σ : Type*} {p m r : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
  (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p)) (f : FreeWeyl K σ m)
  (g : Fin r → FreeWeyl K σ m) (hg : ∀ i, g i ≠ 0)

/-- **Generalized division algorithm (`main.tex:346–382`)**. -/
noncomputable def multiReduceAlgFrom : FreeWeyl K σ m × (Fin r → WeylAlgebra K σ) :=
  (multiReduceAlgFromAux part k S g hg f).1
/-- Quotient identity for `multiReduceAlgFrom`. -/
theorem multiReduceAlgFrom_eq :
    (multiReduceAlgFrom K part k S f g hg).1 =
      f - ∑ i : Fin r, (multiReduceAlgFrom K part k S f g hg).2 i • g i :=
  (multiReduceAlgFromAux part k S g hg f).2.1
/-- Reduction trace property for `multiReduceAlgFrom`. -/
theorem multiReduceAlgFrom_multiReduce :
    MultiReduce K part k S (Set.range g) f (multiReduceAlgFrom K part k S f g hg).1 :=
  (multiReduceAlgFromAux part k S g hg f).2.2.1
/-- Remainder reducedness property for `multiReduceAlgFrom`. -/
theorem multiReduceAlgFrom_isMultiReducedSet :
    IsMultiReducedSet K part k S (multiReduceAlgFrom K part k S f g hg).1 (Set.range g) :=
  (multiReduceAlgFromAux part k S g hg f).2.2.2
end

section
variable (K : Type*) {σ : Type*} {p m r : ℕ} [Field K] [Fintype σ] [LinearOrder σ] [NeZero p]
  (part : σ → Fin p) (f : FreeWeyl K σ m) (g : Fin r → FreeWeyl K σ m) (hg : ∀ i, g i ≠ 0)

/-- **Algorithm 1 (`main.tex:346–382`)**: `multiReduceAlgFrom` at `k = 0`, `S = univ.erase 0`. -/
noncomputable def multiReduceAlg : FreeWeyl K σ m × (Fin r → WeylAlgebra K σ) :=
  multiReduceAlgFrom K part 0 (Finset.univ.erase 0) f g hg
/-- Quotient identity for `multiReduceAlg`. -/
theorem multiReduceAlg_eq :
    (multiReduceAlg K part f g hg).1 =
      f - ∑ i : Fin r, (multiReduceAlg K part f g hg).2 i • g i :=
  multiReduceAlgFrom_eq K part 0 (Finset.univ.erase 0) f g hg
/-- Reduction trace property for `multiReduceAlg`. -/
theorem multiReduceAlg_multiReduce :
    MultiReduce K part 0 (Finset.univ.erase 0) (Set.range g) f (multiReduceAlg K part f g hg).1 :=
  multiReduceAlgFrom_multiReduce K part 0 (Finset.univ.erase 0) f g hg
/-- Remainder reducedness property for `multiReduceAlg`. -/
theorem multiReduceAlg_isMultiReducedSet :
    IsMultiReducedSet K part 0 (Finset.univ.erase 0)
      (multiReduceAlg K part f g hg).1 (Set.range g) :=
  multiReduceAlgFrom_isMultiReducedSet K part 0 (Finset.univ.erase 0) f g hg
end

/-- Every `f` reduces modulo a finite set `G` of nonzero elements to a `(<_k, S)`-reduced rem. -/
theorem exists_multiReduce_isMultiReducedSet (K : Type*) {σ : Type*} {p m : ℕ} [Field K]
    [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (k : Fin p) (S : Finset (Fin p))
    (f : FreeWeyl K σ m) (G : Finset (FreeWeyl K σ m)) (hG : ∀ g ∈ G, g ≠ 0) :
    ∃ rem : FreeWeyl K σ m, MultiReduce K part k S (G : Set (FreeWeyl K σ m)) f rem ∧
      IsMultiReducedSet K part k S rem (G : Set (FreeWeyl K σ m)) := by
  classical
  let e := G.equivFin; let g : Fin G.card → FreeWeyl K σ m := fun i ↦ (e.symm i).1
  have hrange : Set.range g = (G : Set (FreeWeyl K σ m)) := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp [g]⟩⟩
  refine ⟨(multiReduceAlgFrom K part k S f g fun i ↦ hG _ (e.symm i).2).1, ?_, ?_⟩
  · simpa [hrange] using multiReduceAlgFrom_multiReduce K part k S f g _
  · simpa [hrange] using multiReduceAlgFrom_isMultiReducedSet K part k S f g _

end TerminationAndAlgorithm

section SPolynomialAndCriterion

section
variable (K : Type*) {σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
  (part : σ → Fin p) (r : Fin p)

/-- **The `r`-th S-polynomial `S_r(f, g)` (`main.tex:384–385`)**. -/
noncomputable def sPoly {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0) : FreeWeyl K σ m :=
  match termLcm (leader K part r hf) (leader K part r hg) with
  | none => 0
  | some w =>
      (leadingCoeff K part r hf)⁻¹ •
        ((universalPbwBasis K σ (termQuo w (leader K part r hf))) • f) -
      (leadingCoeff K part r hg)⁻¹ •
        ((universalPbwBasis K σ (termQuo w (leader K part r hg))) • g)
/-- Definitional formula for `sPoly`. -/
theorem sPoly_def {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0) :
    sPoly K part r hf hg =
      match termLcm (leader K part r hf) (leader K part r hg) with
      | none => 0
      | some w =>
          (leadingCoeff K part r hf)⁻¹ •
            ((universalPbwBasis K σ (termQuo w (leader K part r hf))) • f) -
          (leadingCoeff K part r hg)⁻¹ •
            ((universalPbwBasis K σ (termQuo w (leader K part r hg))) • g) := by rfl
/-- Reduction of `sPoly` when `termLcm` returns `none`. -/
theorem sPoly_eq_zero_of_termLcm_none {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : termLcm (leader K part r hf) (leader K part r hg) = none) :
    sPoly K part r hf hg = 0 := by rw [sPoly_def, h]
/-- Reduction of `sPoly` when `termLcm` returns `some w`. -/
theorem sPoly_eq_of_termLcm_some {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0)
    {w : Term σ m} (h : termLcm (leader K part r hf) (leader K part r hg) = some w) :
    sPoly K part r hf hg =
      (leadingCoeff K part r hf)⁻¹ •
        ((universalPbwBasis K σ (termQuo w (leader K part r hf))) • f) -
      (leadingCoeff K part r hg)⁻¹ •
        ((universalPbwBasis K σ (termQuo w (leader K part r hg))) • g) := by rw [sPoly_def, h]
/-- `sPoly` vanishes when the `r`-th leaders lie on distinct generator indices. -/
theorem sPoly_eq_zero_of_snd_ne {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0)
    (hne : (leader K part r hf).2 ≠ (leader K part r hg).2) : sPoly K part r hf hg = 0 :=
  sPoly_eq_zero_of_termLcm_none K part r hf hg (termLcm_eq_none_iff.mpr hne)
/-- `sPoly K part r hf hf = 0`. -/
@[simp] theorem sPoly_self {f : FreeWeyl K σ m} (hf : f ≠ 0) : sPoly K part r hf hf = 0 := by
  rw [sPoly_eq_of_termLcm_some K part r hf hf (termLcm_self _), sub_self]
/-- Anti-symmetry `sPoly K part r hg hf = -sPoly K part r hf hg`. -/
theorem sPoly_neg {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0) :
    sPoly K part r hg hf = -sPoly K part r hf hg := by
  cases h : termLcm (leader K part r hf) (leader K part r hg) with
  | none =>
    have h' : termLcm (leader K part r hg) (leader K part r hf) = none := by rwa [termLcm_comm]
    rw [sPoly_eq_zero_of_termLcm_none K part r hf hg h,
      sPoly_eq_zero_of_termLcm_none K part r hg hf h', neg_zero]
  | some w =>
    have h' : termLcm (leader K part r hg) (leader K part r hf) = some w := by rwa [termLcm_comm]
    rw [sPoly_eq_of_termLcm_some K part r hf hg h,
      sPoly_eq_of_termLcm_some K part r hg hf h', neg_sub]
/-- `sPoly K part r hf hg` lies in `Submodule.span (WeylAlgebra K σ) {f, g}`. -/
theorem sPoly_mem_span {f g : FreeWeyl K σ m} (hf : f ≠ 0) (hg : g ≠ 0) :
    sPoly K part r hf hg ∈ Submodule.span (WeylAlgebra K σ) {f, g} := by
  cases h : termLcm (leader K part r hf) (leader K part r hg) with
  | none => rw [sPoly_eq_zero_of_termLcm_none K part r hf hg h]; exact Submodule.zero_mem _
  | some w =>
    rw [sPoly_eq_of_termLcm_some K part r hf hg h, ← smul_assoc, ← smul_assoc]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert f _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem f rfl)))
end

/-- Support bound for `sPoly K part r hf hg` when `termLcm = some w`. -/
theorem sPoly_termSupport_bound {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {r : Fin p} {f g : FreeWeyl K σ m} {hf : f ≠ 0} {hg : g ≠ 0}
    {w : Term σ m} (hw : termLcm (leader K part r hf) (leader K part r hg) = some w) :
    ∀ v ∈ termSupport K (sPoly K part r hf hg), termLT part r v w ∧
      ∀ j : Fin p, termBlockOrder part j v ≤
        max (monBlockOrder part j (termQuo w (leader K part r hf)) +
            termBlockOrder part j (leader K part j hf))
          (monBlockOrder part j (termQuo w (leader K part r hg)) +
            termBlockOrder part j (leader K part j hg)) := by
  let θ₁ := termQuo w (leader K part r hf); let θ₂ := termQuo w (leader K part r hg)
  have hqw₁ : termMulMon θ₁ (leader K part r hf) = w :=
    termMulMon_termQuo (termDivides_left_of_termLcm_eq_some hw)
  have hqw₂ : termMulMon θ₂ (leader K part r hg) = w :=
    termMulMon_termQuo (termDivides_right_of_termLcm_eq_some hw)
  have hcoeff_w : termCoeff K (sPoly K part r hf hg) w = 0 := by
    have hc₁ : termCoeff K ((universalPbwBasis K σ θ₁) • f) w = leadingCoeff K part r hf := by
      rw [← hqw₁, termCoeff_pbwBasis_smul_leader]
    have hc₂ : termCoeff K ((universalPbwBasis K σ θ₂) • g) w = leadingCoeff K part r hg := by
      rw [← hqw₂, termCoeff_pbwBasis_smul_leader]
    rw [sPoly_eq_of_termLcm_some K part r hf hg hw, termCoeff_sub, termCoeff_smul, termCoeff_smul]
    change (leadingCoeff K part r hf)⁻¹ * termCoeff K ((universalPbwBasis K σ θ₁) • f) w -
      (leadingCoeff K part r hg)⁻¹ * termCoeff K ((universalPbwBasis K σ θ₂) • g) w = 0
    rw [hc₁, hc₂, inv_mul_cancel₀ (leadingCoeff_ne_zero K part r hf),
      inv_mul_cancel₀ (leadingCoeff_ne_zero K part r hg), sub_self]
  intro v hv
  have hv_ne : v ≠ w := fun hveq ↦ (mem_termSupport_iff K).mp hv (hveq ▸ hcoeff_w)
  rw [sPoly_eq_of_termLcm_some K part r hf hg hw] at hv
  rcases mem_termSupport_sub_subset K hv with hv₁ | hv₂
  · obtain ⟨hk, hj⟩ := termSupport_pbwBasis_smul_bound part r θ₁ hf v
      (termSupport_smul_subset K _ _ hv₁)
    rw [hqw₁] at hk; exact ⟨hk.resolve_right hv_ne, fun j ↦ (hj j).trans (le_max_left _ _)⟩
  · obtain ⟨hk, hj⟩ := termSupport_pbwBasis_smul_bound part r θ₂ hg v
      (termSupport_smul_subset K _ _ hv₂)
    rw [hqw₂] at hk; exact ⟨hk.resolve_right hv_ne, fun j ↦ (hj j).trans (le_max_right _ _)⟩

/-- **Proposition 3.6(ii) (generalized form, `main.tex:394`)**. -/
theorem isMultiReducedSet_eq_zero_of_isMultiGrobnerBasisFrom {K σ : Type*} {p m : ℕ}
    [CommRing K] [Fintype σ] [LinearOrder σ] {part : σ → Fin p} {k : Fin p}
    {S : Finset (Fin p)} {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)}
    {G : Finset (FreeWeyl K σ m)} (hG : IsMultiGrobnerBasisFrom K part k S N G)
    {f : FreeWeyl K σ m} (hfN : f ∈ N)
    (hred : IsMultiReducedSet K part k S f (G : Set (FreeWeyl K σ m))) : f = 0 := by
  by_contra hf
  obtain ⟨g, hgG, hg, hdiv, hord⟩ :=
    ((isMultiGrobnerBasisFrom_iff K part k S N G).mp hG).2.2 f hf hfN
  exact not_isMultiReducedFor_of_leader_reducible hf hg hdiv hord
    ((isMultiReducedSet_iff K part k S f (G : Set _)).mp hred g hgG)

/-- **Proposition 3.6(i) (generalized form, `main.tex:392`)**. -/
theorem mem_iff_multiReduce_zero_of_isMultiGrobnerBasisFrom {K σ : Type*} {p m : ℕ}
    [Field K] [Fintype σ] [LinearOrder σ] {part : σ → Fin p} {k : Fin p}
    {S : Finset (Fin p)} {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)}
    {G : Finset (FreeWeyl K σ m)} (hG : IsMultiGrobnerBasisFrom K part k S N G)
    (f : FreeWeyl K σ m) : f ∈ N ↔ MultiReduce K part k S (G : Set (FreeWeyl K σ m)) f 0 := by
  obtain ⟨hGsub, hGne, _⟩ := (isMultiGrobnerBasisFrom_iff K part k S N G).mp hG
  constructor
  · intro hfN
    obtain ⟨rem, hred, hrem⟩ := exists_multiReduce_isMultiReducedSet K part k S f G hGne
    rwa [isMultiReducedSet_eq_zero_of_isMultiGrobnerBasisFrom hG
      ((mem_iff_of_multiReduce hGsub hred).mp hfN) hrem] at hred
  · intro hred; simpa [sub_zero] using Submodule.span_le.mpr hGsub (multiReduce_sub_mem_span hred)

/-- A `(<_k, S)`-Gröbner basis of `N` generates `N` as a `WeylAlgebra K σ`-submodule. -/
theorem span_eq_of_isMultiGrobnerBasisFrom {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] {part : σ → Fin p} {k : Fin p} {S : Finset (Fin p)}
    {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)} {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasisFrom K part k S N G) :
    Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m)) = N :=
  le_antisymm (Submodule.span_le.mpr ((isMultiGrobnerBasisFrom_iff K part k S N G).mp hG).1)
    fun f hfN ↦ by simpa [sub_zero] using
      multiReduce_sub_mem_span ((mem_iff_multiReduce_zero_of_isMultiGrobnerBasisFrom hG f).mp hfN)

/-- **Proposition 3.6(ii) (`main.tex:394`)**. -/
theorem prop_3_6_ii {K σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ] [LinearOrder σ]
    [NeZero p] {part : σ → Fin p} {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)}
    {G : Finset (FreeWeyl K σ m)} (hG : IsMultiGrobnerBasis K part N G)
    {f : FreeWeyl K σ m} (hfN : f ∈ N)
    (hred : IsMultiReducedSet K part 0 (Finset.univ.erase 0) f (G : Set (FreeWeyl K σ m))) :
    f = 0 :=
  isMultiReducedSet_eq_zero_of_isMultiGrobnerBasisFrom
    ((isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K part N G).mp hG) hfN hred

/-- **Proposition 3.6(i) (`main.tex:392`)**. -/
theorem prop_3_6_i {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ] [NeZero p]
    {part : σ → Fin p} {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)}
    {G : Finset (FreeWeyl K σ m)} (hG : IsMultiGrobnerBasis K part N G) (f : FreeWeyl K σ m) :
    f ∈ N ↔ MultiReduce K part 0 (Finset.univ.erase 0) (G : Set (FreeWeyl K σ m)) f 0 :=
  mem_iff_multiReduce_zero_of_isMultiGrobnerBasisFrom
    ((isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K part N G).mp hG) f

/-- A generalized Gröbner basis `G` of `N` generates `N`. -/
theorem span_eq_of_isMultiGrobnerBasis {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] [NeZero p] {part : σ → Fin p}
    {N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)} {G : Finset (FreeWeyl K σ m)}
    (hG : IsMultiGrobnerBasis K part N G) :
    Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m)) = N :=
  span_eq_of_isMultiGrobnerBasisFrom
    ((isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K part N G).mp hG)

private lemma weylSupport_subset_of_mem_span {K σ : Type*} [CommRing K] {P : Set (WeylMonomial σ)}
    {D : WeylAlgebra K σ} (hD : D ∈ Submodule.span K ((universalPbwBasis K σ) '' P)) :
    ∀ ζ ∈ weylSupport K D, ζ ∈ P := by
  classical
  refine Submodule.span_induction (p := fun z _ ↦ ∀ ζ ∈ weylSupport K z, ζ ∈ P) ?_
    (fun _ h ↦ by simp [weylSupport_def] at h)
    (fun x y _ _ hx hy ζ hζ ↦ by
      rw [weylSupport_def, map_add] at hζ
      rcases Finset.mem_union.mp (Finsupp.support_add hζ) with h | h <;>
        [exact hx ζ (by rwa [weylSupport_def]); exact hy ζ (by rwa [weylSupport_def])])
    (fun c x _ hx ζ hζ ↦ by
      rw [weylSupport_def, map_smul] at hζ
      exact hx ζ (by rw [weylSupport_def]; exact Finsupp.support_smul hζ)) hD
  rintro _ ⟨τ, hτ, rfl⟩ ζ hζ; rw [weylSupport_def, Module.Basis.repr_self] at hζ
  exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hζ)) ▸ hτ

private noncomputable def sEval {K σ : Type*} {m : ℕ} [CommRing K]
    (t : K × WeylMonomial σ × FreeWeyl K σ m) : FreeWeyl K σ m :=
  t.1 • ((universalPbwBasis K σ t.2.1) • t.2.2)

private noncomputable def entryLead {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ]
    [LinearOrder σ] (part : σ → Fin p) (r : Fin p) (u₀ : Term σ m)
    (t : K × WeylMonomial σ × FreeWeyl K σ m) : Term σ m :=
  by classical exact if ht : t.2.2 ≠ 0 then termMulMon t.2.1 (leader K part r ht) else u₀

private lemma entryLead_eq {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (r : Fin p) (u₀ : Term σ m)
    {t : K × WeylMonomial σ × FreeWeyl K σ m} (ht : t.2.2 ≠ 0) :
    entryLead part (K := K) r u₀ t = termMulMon t.2.1 (leader K part r ht) := by
  simp only [entryLead]; split_ifs; rfl

private def IsSAdmEntry {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (S : Finset (Fin p)) (G : Set (FreeWeyl K σ m))
    {f : FreeWeyl K σ m} (hf : f ≠ 0) (t : K × WeylMonomial σ × FreeWeyl K σ m) : Prop :=
  t.1 ≠ 0 ∧ t.2.2 ∈ G ∧ ∃ hg : t.2.2 ≠ 0,
    ∀ i ∈ S, monBlockOrder part i t.2.1 + termBlockOrder part i (leader K part i hg) ≤
      termBlockOrder part i (leader K part i hf)

private lemma list_sum_eq_filter_add_filter_not {α M : Type*} [AddCommMonoid M]
    (l : List α) (p : α → Bool) (F : α → M) :
    (l.map F).sum = ((l.filter p).map F).sum + ((l.filter (!p ·)).map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hpa : p a <;> [simp [hpa, ih, add_left_comm]; simp [hpa, ih, add_assoc]]

private lemma list_termCoeff_sum {K σ : Type*} {m : ℕ} [CommRing K]
    (l : List (FreeWeyl K σ m)) (w : Term σ m) :
    termCoeff K l.sum w = (l.map fun z ↦ termCoeff K z w).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]

private lemma sum_weylSupport_list {K σ : Type*} {m : ℕ} [CommRing K]
    (c : K) (D : WeylAlgebra K σ) (g : FreeWeyl K σ m) :
    ((weylSupport K D).toList.map fun ζ ↦ sEval (c * weylCoeff K D ζ, ζ, g)).sum =
      c • (D • g) := by
  classical rw [Finset.sum_map_toList]
  conv_rhs => rw [← sum_weylSupport K D, Finset.sum_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ζ _ ↦ by simp only [sEval, smul_assoc, smul_smul]

private lemma expand_weyl_mul_list {K σ : Type*} {m : ℕ} [CommRing K]
    (c : K) (D : WeylAlgebra K σ) (L : List (K × WeylMonomial σ × FreeWeyl K σ m)) :
    c • (D • (L.map sEval).sum) =
      ((L.flatMap fun t ↦ (weylSupport K (D * universalPbwBasis K σ t.2.1)).toList.map
        fun ζ ↦ (c * t.1 * weylCoeff K (D * universalPbwBasis K σ t.2.1) ζ, ζ, t.2.2)).map
        sEval).sum := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, ih, List.flatMap_cons, List.map_append,
      List.sum_append, add_left_inj, List.map_map, Function.comp_def, sEval]
    rw [smul_comm D t.1, ← mul_smul, ← mul_smul D]
    exact (sum_weylSupport_list (c * t.1) (D * universalPbwBasis K σ t.2.1) t.2.2).symm

section
variable {K σ : Type*} {p m : ℕ} [Field K] [Fintype σ] [LinearOrder σ]

private lemma weyl_drop_list_bound {part : σ → Fin p} {r : Fin p} {S : Finset (Fin p)}
    {G : Set (FreeWeyl K σ m)} {f : FreeWeyl K σ m} (hf : f ≠ 0) (w : Term σ m)
    {c₀ : K} {d : WeylAlgebra K σ} {g₀ : FreeWeyl K σ m} (hc₀ : c₀ ≠ 0) (hg₀G : g₀ ∈ G)
    (hg₀ : g₀ ≠ 0) {θ₀ : WeylMonomial σ} (hθ₀ : termMulMon θ₀ (leader K part r hg₀) = w)
    (hS₀ : ∀ i ∈ S, monBlockOrder part i θ₀ + termBlockOrder part i (leader K part i hg₀) ≤
      termBlockOrder part i (leader K part i hf))
    (hd_mem : d ∈ Submodule.span K ((universalPbwBasis K σ) '' {ζ |
      (∀ j, monBlockOrder part j ζ ≤ monBlockOrder part j θ₀) ∧
      monTotalOrder ζ < monTotalOrder θ₀})) :
    let L := (weylSupport K d).toList.map fun ζ ↦ (c₀ * weylCoeff K d ζ, ζ, g₀)
    (L.map sEval).sum = c₀ • (d • g₀) ∧
    ∀ t ∈ L, IsSAdmEntry part S G hf t ∧
      termLT part r (entryLead part (K := K) r (leader K part r hf) t) w := by
  classical
  refine ⟨by rw [List.map_map]; exact sum_weylSupport_list c₀ d g₀, fun x hx ↦ ?_⟩
  rcases List.mem_map.mp hx with ⟨ζ, hζ, rfl⟩
  have hζs := Finset.mem_toList.mp hζ
  have hζbd := weylSupport_subset_of_mem_span hd_mem ζ hζs
  refine ⟨⟨mul_ne_zero hc₀ ((mem_weylSupport_iff K).mp hζs), hg₀G, hg₀, fun i hiS ↦
    (Nat.add_le_add_right (hζbd.1 i) _).trans (hS₀ i hiS)⟩, ?_⟩
  rw [entryLead_eq part r (leader K part r hf) hg₀, ← hθ₀]
  exact termLT_mul_right part r _ (monLT_of_blockOrder_le_and_totalOrder_lt part r hζbd.1 hζbd.2)

private lemma exists_sPoly_tail_rep {part : σ → Fin p} {r : Fin p} {S : Finset (Fin p)}
    {G : Finset (FreeWeyl K σ m)} (hsPoly : ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0),
      ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
        MultiReduce K part r S (G : Set (FreeWeyl K σ m)) (sPoly K part r hg₁ hg₂) 0)
    {f : FreeWeyl K σ m} (hf : f ≠ 0) {w wLcm : Term σ m} {θ₁ θ₂ : WeylMonomial σ}
    {g₁ g₂ : FreeWeyl K σ m} (hg₁G : g₁ ∈ (G : Set _)) (hg₂G : g₂ ∈ (G : Set _))
    (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {a₁ : K} (ha₁ : a₁ ≠ 0)
    (hwLcm : termLcm (leader K part r hg₁) (leader K part r hg₂) = some wLcm)
    (hdiv_lcm : termDivides wLcm w)
    (hθ₁ : θ₁ = monMul (termQuo w wLcm) (termQuo wLcm (leader K part r hg₁)))
    (hθ₂ : θ₂ = monMul (termQuo w wLcm) (termQuo wLcm (leader K part r hg₂)))
    (hS₁ : ∀ i ∈ S, monBlockOrder part i θ₁ + termBlockOrder part i (leader K part i hg₁) ≤
      termBlockOrder part i (leader K part i hf))
    (hS₂ : ∀ i ∈ S, monBlockOrder part i θ₂ + termBlockOrder part i (leader K part i hg₂) ≤
      termBlockOrder part i (leader K part i hf)) :
    ∃ L_s : List (K × WeylMonomial σ × FreeWeyl K σ m),
      a₁ • (universalPbwBasis K σ (termQuo w wLcm) • sPoly K part r hg₁ hg₂) =
        (L_s.map sEval).sum ∧
      ∀ t ∈ L_s, IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t ∧
        termLT part r (entryLead part (K := K) r (leader K part r hf) t) w := by
  by_cases hs0 : sPoly K part r hg₁ hg₂ = 0
  · exact ⟨[], by simp [hs0], fun _ h ↦ by simp at h⟩
  · obtain ⟨L₀, hL₀_sum, hL₀_prop⟩ :=
      exists_rep_of_multiReduce hs0 (hsPoly _ hg₁G hg₁ _ hg₂G hg₂)
    rw [sub_zero] at hL₀_sum; let b := universalPbwBasis K σ; let τ := termQuo w wLcm
    let L_s := L₀.flatMap fun t ↦ (weylSupport K (b τ * b t.2.1)).toList.map fun ζ ↦
      (a₁ * t.1 * weylCoeff K (b τ * b t.2.1) ζ, ζ, t.2.2)
    refine ⟨L_s, by rw [hL₀_sum]; exact expand_weyl_mul_list a₁ (b τ) L₀, fun x hx ↦ ?_⟩
    rcases List.mem_flatMap.mp hx with ⟨t, htL₀, hxt⟩
    rcases List.mem_map.mp hxt with ⟨ζ, hζ, rfl⟩
    have hζs := Finset.mem_toList.mp hζ
    obtain ⟨htc, htG, htg, htk, htS⟩ := hL₀_prop t htL₀
    have hζbd :=
      weylSupport_subset_of_mem_span (pbwBasis_mul_mem_span (K := K) part τ t.2.1) ζ hζs
    refine ⟨⟨mul_ne_zero (mul_ne_zero ha₁ htc) ((mem_weylSupport_iff K).mp hζs), htG, htg,
      fun i hiS ↦ ?_⟩, ?_⟩
    · have hi_s := (sPoly_termSupport_bound hwLcm _ (leader_mem_termSupport part i hs0)).2 i
      have hi_ζ : monBlockOrder part i ζ ≤ monBlockOrder part i τ + monBlockOrder part i t.2.1 :=
        by simpa [monBlockOrder_monMul] using hζbd i
      dsimp only [τ] at hi_ζ; have hts := htS i hiS; dsimp only
      rcases le_max_iff.mp hi_s with hs1 | hs2
      · have := hS₁ i hiS; rw [hθ₁, monBlockOrder_monMul] at this; omega
      · have := hS₂ i hiS; rw [hθ₂, monBlockOrder_monMul] at this; omega
    · rw [entryLead_eq part r (leader K part r hf) (t := (_, ζ, t.2.2)) htg]
      have h1 : b τ * b t.2.1 - b (monMul τ t.2.1) ∈ Submodule.span K (b '' {η |
          monLT part r η (monMul τ t.2.1) ∨ η = monMul τ t.2.1}) := by
        refine Submodule.span_mono ?_ (pbwBasis_mul_sub_monMul_mem_span part τ t.2.1)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨η, Or.inl (monLT_of_blockOrder_le_and_totalOrder_lt part r h1 h2), rfl⟩
      have h_span := Submodule.add_mem _ h1 (Submodule.subset_span (⟨_, Or.inr rfl, rfl⟩ :
        b (monMul τ t.2.1) ∈ b '' {η | monLT part r η (monMul τ t.2.1) ∨ η = monMul τ t.2.1}))
      rw [sub_add_cancel] at h_span
      have h_hs_lt := (sPoly_termSupport_bound hwLcm _ (leader_mem_termSupport part r hs0)).1
      have ht_lt_lcm : termLT part r (termMulMon t.2.1 (leader K part r htg)) wLcm := by
        rcases htk with h1 | h1 <;> [exact termLT_trans h1 h_hs_lt; exact h1 ▸ h_hs_lt]
      have hτ_lt : termLT part r (termMulMon (monMul τ t.2.1) (leader K part r htg)) w := by
        rw [← termMulMon_termMulMon, ← termMulMon_termQuo hdiv_lcm]
        exact termLT_mul_left part r τ ht_lt_lcm
      rcases weylSupport_subset_of_mem_span h_span ζ hζs with h1 | rfl <;>
        [exact termLT_trans (termLT_mul_right part r _ h1) hτ_lt; exact hτ_lt]

private lemma exists_reducer_of_isSAdmissible {part : σ → Fin p} {r : Fin p} {S : Finset (Fin p)}
    {G : Finset (FreeWeyl K σ m)} (hsPoly : ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0),
      ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
        MultiReduce K part r S (G : Set (FreeWeyl K σ m)) (sPoly K part r hg₁ hg₂) 0)
    {f : FreeWeyl K σ m} (hf : f ≠ 0)
    (hrep : ∃ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      f = (L.map sEval).sum ∧ ∀ t ∈ L, IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t) :
    ∃ g ∈ G, ∃ (hg : g ≠ 0), termDivides (leader K part r hg) (leader K part r hf) ∧
      ∀ i ∈ S, monBlockOrder part i (termQuo (leader K part r hf) (leader K part r hg)) +
        termBlockOrder part i (leader K part i hg) ≤
        termBlockOrder part i (leader K part i hf) := by
  classical
  let leadOf := entryLead part (K := K) r (leader K part r hf)
  have hleadOf : ∀ t (ht : t.2.2 ≠ 0), leadOf t = termMulMon t.2.1 (leader K part r ht) :=
    fun t ht ↦ entryLead_eq part r (leader K part r hf) ht
  have hcz : ∀ (t : K × WeylMonomial σ × FreeWeyl K σ m) (v : Term σ m),
      IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t →
      termLT part r (leadOf t) v → termCoeff K (sEval t) v = 0 := by
    rintro t v ⟨_, _, htg, _⟩ hlt; rw [hleadOf t htg] at hlt; by_contra hnz
    rcases (termSupport_pbwBasis_smul_bound part r t.2.1 htg v
      (termSupport_smul_subset K t.1 _ ((mem_termSupport_iff K).mpr hnz))).1 with h | rfl <;>
      exact termLT_irrefl part r _ (by first | exact termLT_trans h hlt | exact hlt)
  have hmax : ∀ L : List (K × WeylMonomial σ × FreeWeyl K σ m), L ≠ [] →
      ∃ w, (∃ t₀ ∈ L, leadOf t₀ = w) ∧
        ∀ t ∈ L, termLT part r (leadOf t) w ∨ leadOf t = w := fun L hL ↦ by
    let T := (L.map leadOf).toFinset
    have hT : T.Nonempty := let ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil L hL
      ⟨_, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t₀, ht₀, rfl⟩)⟩
    obtain ⟨w, hwT, hwmax⟩ := finset_max_of_sto (termLT part r)
      termLT_trans (termLT_trichotomous part r) T hT
    rcases List.mem_map.mp (List.mem_toFinset.mp hwT) with ⟨t₀, ht₀, rfl⟩
    exact ⟨leadOf t₀, ⟨t₀, ht₀, rfl⟩,
      fun t ht ↦ hwmax _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))⟩
  have hwf_lex : WellFounded (Prod.Lex (termLT (m := m) part r) ((· < ·) : ℕ → ℕ → Prop)) :=
    WellFounded.prod_lex (wellFoundedLT_termLT part r) wellFounded_lt
  have hmain : ∀ q : Term σ m × ℕ, ∀ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      f = (L.map sEval).sum → (∀ t ∈ L, IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t) →
      (∀ t ∈ L, termLT part r (leadOf t) q.1 ∨ leadOf t = q.1) →
      L.countP (fun t ↦ decide (leadOf t = q.1)) ≤ q.2 →
      ∃ g ∈ G, ∃ (hg : g ≠ 0), termDivides (leader K part r hg) (leader K part r hf) ∧
        ∀ i ∈ S, monBlockOrder part i (termQuo (leader K part r hf) (leader K part r hg)) +
          termBlockOrder part i (leader K part i hg) ≤
          termBlockOrder part i (leader K part i hf) := by
    intro q; induction q using hwf_lex.induction with
    | h q ih =>
      rcases q with ⟨w, k⟩; intro L hL_sum hL_adm hL_le hL_cnt
      have hL_ne : L ≠ [] := fun h0 ↦ hf (by rw [hL_sum, h0, List.map_nil, List.sum_nil])
      let pHit : K × WeylMonomial σ × FreeWeyl K σ m → Bool := fun t ↦ decide (leadOf t = w)
      let hits := L.filter pHit; let rest := L.filter (!pHit ·)
      have hsplit : f = (hits.map sEval).sum + (rest.map sEval).sum := by
        rw [hL_sum, list_sum_eq_filter_add_filter_not L pHit sEval]
      have hrest_zero : termCoeff K (rest.map sEval).sum w = 0 := by
        rw [list_termCoeff_sum, List.sum_eq_zero]; intro a ha
        rcases List.mem_map.mp ha with ⟨_, hz, rfl⟩; rcases List.mem_map.mp hz with ⟨t, ht, rfl⟩
        have htL := (List.mem_filter.mp ht).1
        exact hcz t w (hL_adm t htL)
          ((hL_le t htL).resolve_right (by simpa [pHit] using (List.mem_filter.mp ht).2))
      cases hhits : hits with
      | nil =>
        obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hw'max⟩ := hmax L hL_ne
        have hlt' : termLT part r (leadOf t₀) w := (hL_le t₀ ht₀).resolve_right fun heq ↦ by
          have hm : t₀ ∈ hits := List.mem_filter.mpr ⟨ht₀, by simp [pHit, heq]⟩
          rw [hhits] at hm; simp at hm
        exact ih (leadOf t₀, L.length) (Prod.Lex.left _ _ hlt') L hL_sum hL_adm hw'max
          List.countP_le_length
      | cons t₁ tail =>
        have ht₁_hit : t₁ ∈ hits := hhits ▸ List.mem_cons_self
        have ht₁_lead : leadOf t₁ = w :=
          of_decide_eq_true (by simpa [pHit] using (List.mem_filter.mp ht₁_hit).2)
        obtain ⟨hc₁, hg₁G, hg₁, hS₁⟩ := hL_adm t₁ (List.mem_filter.mp ht₁_hit).1
        rw [hleadOf t₁ hg₁] at ht₁_lead
        cases tail with
        | nil =>
          have hcoeff_nz : termCoeff K f w ≠ 0 := by
            rw [hsplit, hhits, List.map_singleton, List.sum_singleton, termCoeff_add, hrest_zero,
              add_zero]
            dsimp only [sEval]; rw [termCoeff_smul, ← ht₁_lead, termCoeff_pbwBasis_smul_leader]
            exact mul_ne_zero hc₁ (leadingCoeff_ne_zero K part r hg₁)
          have hw_eq : leader K part r hf = w := eq_leader_of_mem_of_forall _
            ((mem_termSupport_iff K).mpr hcoeff_nz) fun v hv ↦ by
              rcases termLT_trichotomous part r v w with hlt | rfl | hgt
              · exact Or.inl hlt
              · exact Or.inr rfl
              · exfalso; apply (mem_termSupport_iff K).mp hv; rw [hL_sum, list_termCoeff_sum]
                refine List.sum_eq_zero fun a ha ↦ ?_
                rcases List.mem_map.mp ha with ⟨_, hz, rfl⟩
                rcases List.mem_map.mp hz with ⟨t, htL, rfl⟩
                exact hcz t v (hL_adm t htL) (by
                  rcases hL_le t htL with h | h <;> [exact termLT_trans h hgt; exact h ▸ hgt])
          exact ⟨t₁.2.2, hg₁G, hg₁, hw_eq.symm ▸ ht₁_lead ▸ termDivides_termMulMon _ _,
            fun i hiS ↦ by rw [hw_eq, ← ht₁_lead, termQuo_termMulMon]; exact hS₁ i hiS⟩
        | cons t₂ hits_tail =>
          have ht₂_hit : t₂ ∈ hits := hhits ▸ List.mem_cons_of_mem _ List.mem_cons_self
          have ht₂_lead : leadOf t₂ = w :=
            of_decide_eq_true (by simpa [pHit] using (List.mem_filter.mp ht₂_hit).2)
          obtain ⟨hc₂, hg₂G, hg₂, hS₂⟩ := hL_adm t₂ (List.mem_filter.mp ht₂_hit).1
          rw [hleadOf t₂ hg₂] at ht₂_lead
          obtain ⟨wLcm, hwLcm, hdiv_lcm⟩ := termLcm_minimal
            (ht₁_lead ▸ termDivides_termMulMon t₁.2.1 _)
            (ht₂_lead ▸ termDivides_termMulMon t₂.2.1 _)
          let τ := termQuo w wLcm
          let θ₁' := termQuo wLcm (leader K part r hg₁)
          let θ₂' := termQuo wLcm (leader K part r hg₂)
          have hmul : ∀ {θ : WeylMonomial σ} {g : FreeWeyl K σ m} (hg : g ≠ 0),
              termMulMon θ (leader K part r hg) = w → termDivides (leader K part r hg) wLcm →
              θ = monMul τ (termQuo wLcm (leader K part r hg)) := fun hg htw hdl ↦ by
            rw [← termMulMon_right_inj _ _ (leader K part r hg), ← termMulMon_termMulMon,
              termMulMon_termQuo hdl, termMulMon_termQuo hdiv_lcm, htw]
          have hθ₁_eq := hmul hg₁ ht₁_lead (termDivides_left_of_termLcm_eq_some hwLcm)
          have hθ₂_eq := hmul hg₂ ht₂_lead (termDivides_right_of_termLcm_eq_some hwLcm)
          let b := universalPbwBasis K σ
          let d₁ := b t₁.2.1 - b τ * b θ₁'; let d₂ := b t₂.2.1 - b τ * b θ₂'
          have hd_mem : ∀ {θ θ' : WeylMonomial σ}, θ = monMul τ θ' →
              b θ - b τ * b θ' ∈ Submodule.span K (b '' {ζ |
                (∀ j, monBlockOrder part j ζ ≤ monBlockOrder part j θ) ∧
                monTotalOrder ζ < monTotalOrder θ}) := fun {θ θ'} hθ ↦ by
            have hd := Submodule.neg_mem _ (pbwBasis_mul_sub_monMul_mem_span (K := K) part τ θ')
            rwa [← hθ, neg_sub] at hd
          let a₁ := t₁.1 * leadingCoeff K part r hg₁
          have ha₁ : a₁ ≠ 0 := mul_ne_zero hc₁ (leadingCoeff_ne_zero K part r hg₁)
          let c₂' := t₂.1 + a₁ * (leadingCoeff K part r hg₂)⁻¹
          let c_d₂ := -(a₁ * (leadingCoeff K part r hg₂)⁻¹)
          have hcd₂ : c_d₂ ≠ 0 := neg_ne_zero.mpr
            (mul_ne_zero ha₁ (inv_ne_zero (leadingCoeff_ne_zero K part r hg₂)))
          let L_d₁ := (weylSupport K d₁).toList.map fun ζ ↦ (t₁.1 * weylCoeff K d₁ ζ, ζ, t₁.2.2)
          let L_d₂ := (weylSupport K d₂).toList.map fun ζ ↦ (c_d₂ * weylCoeff K d₂ ζ, ζ, t₂.2.2)
          let L_lead : List (K × WeylMonomial σ × FreeWeyl K σ m) :=
            if hc₂' : c₂' = 0 then [] else [(c₂', t₂.2.1, t₂.2.2)]
          obtain ⟨L_s, hLs_sum, hLs_prop⟩ := exists_sPoly_tail_rep hsPoly hf hg₁G hg₂G
            hg₁ hg₂ ha₁ hwLcm hdiv_lcm hθ₁_eq hθ₂_eq hS₁ hS₂
          obtain ⟨hLd₁_sum, hLd₁_prop⟩ :=
            weyl_drop_list_bound hf w hc₁ hg₁G hg₁ ht₁_lead hS₁ (hd_mem hθ₁_eq)
          obtain ⟨hLd₂_sum, hLd₂_prop⟩ :=
            weyl_drop_list_bound hf w hcd₂ hg₂G hg₂ ht₂_lead hS₂ (hd_mem hθ₂_eq)
          let L_rep := L_lead ++ L_s ++ L_d₁ ++ L_d₂
          have hpair : sEval t₁ + sEval t₂ = (L_rep.map sEval).sum := by
            have hLlead : (L_lead.map sEval).sum = c₂' • (b t₂.2.1 • t₂.2.2) := by
              simp only [L_lead]; split_ifs with hc0 <;> simp [hc0, sEval, b]
            have ha1c1 : a₁ * (leadingCoeff K part r hg₁)⁻¹ = t₁.1 :=
              mul_inv_cancel_right₀ (leadingCoeff_ne_zero K part r hg₁) t₁.1
            simp only [L_rep, List.map_append, List.sum_append]
            rw [← hLs_sum, hLlead, hLd₁_sum, hLd₂_sum,
              sPoly_eq_of_termLcm_some K part r hg₁ hg₂ hwLcm]
            simp only [smul_sub]
            rw [smul_comm (b τ) (leadingCoeff K part r hg₁)⁻¹,
              smul_comm (b τ) (leadingCoeff K part r hg₂)⁻¹, smul_smul, smul_smul, ha1c1]
            dsimp only [sEval, b, d₁, d₂, c₂', c_d₂]
            simp only [sub_smul, smul_sub, ← mul_smul, add_smul, neg_smul]; abel
          let L' := L_rep ++ hits_tail ++ rest
          have hL'_sum : f = (L'.map sEval).sum := by
            have hhits_sum : (hits.map sEval).sum =
                sEval t₁ + sEval t₂ + (hits_tail.map sEval).sum := by rw [hhits]; simp [add_assoc]
            rw [hsplit, hhits_sum, hpair]
            simp only [L', List.map_append, List.sum_append, add_assoc]
          have hL'_props : ∀ t ∈ L', IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t ∧
              (termLT part r (leadOf t) w ∨ leadOf t = w) := fun x hx ↦ by
            simp only [L', L_rep, List.mem_append] at hx
            rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
            · dsimp only [L_lead] at hx; split_ifs at hx with hc0
              · simp at hx
              · simp only [List.mem_singleton] at hx; subst hx
                exact ⟨⟨hc0, hg₂G, hg₂, hS₂⟩,
                  Or.inr (by rw [hleadOf (c₂', t₂.2.1, t₂.2.2) hg₂, ht₂_lead])⟩
            · exact ⟨(hLs_prop x hx).1, Or.inl (hLs_prop x hx).2⟩
            · exact ⟨(hLd₁_prop x hx).1, Or.inl (hLd₁_prop x hx).2⟩
            · exact ⟨(hLd₂_prop x hx).1, Or.inl (hLd₂_prop x hx).2⟩
            · have hm :=
                List.mem_filter.mp (hhits ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
              exact ⟨hL_adm x hm.1, Or.inr (of_decide_eq_true (by simpa [pHit] using hm.2))⟩
            · exact ⟨hL_adm x (List.mem_filter.mp hx).1, hL_le x (List.mem_filter.mp hx).1⟩
          have hcnt_lt : L'.countP pHit < k := by
            change L.countP pHit ≤ k at hL_cnt
            have h1 : L_lead.countP pHit ≤ 1 :=
              List.countP_le_length.trans (by dsimp only [L_lead]; split_ifs <;> simp)
            have h0 : ∀ L₀ : List (K × WeylMonomial σ × FreeWeyl K σ m),
                (∀ x ∈ L₀, termLT part r (leadOf x) w) → L₀.countP pHit = 0 :=
              fun L₀ hlt ↦ List.countP_eq_zero.mpr fun x hx ↦ by
                simp only [pHit, decide_eq_true_eq]
                exact fun heq ↦ termLT_irrefl part r w (heq ▸ hlt x hx)
            have h5 : hits_tail.countP pHit ≤ hits_tail.length := List.countP_le_length
            have h6 : rest.countP pHit = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
              simpa using (List.mem_filter.mp hx).2
            have hlen : L.countP pHit = hits_tail.length + 2 := by
              rw [List.countP_eq_length_filter]; change hits.length = _; rw [hhits]; simp
            simp only [L', L_rep, List.countP_append, h0 L_s (fun x hx ↦ (hLs_prop x hx).2),
              h0 L_d₁ (fun x hx ↦ (hLd₁_prop x hx).2), h0 L_d₂ (fun x hx ↦ (hLd₂_prop x hx).2),
              h6, add_zero]; omega
          exact ih (w, L'.countP pHit) (Prod.Lex.right w hcnt_lt) L' hL'_sum
            (fun t ht ↦ (hL'_props t ht).1) (fun t ht ↦ (hL'_props t ht).2) le_rfl
  obtain ⟨L, hL_sum, hL_adm⟩ := hrep
  by_cases hL0 : L = []
  · exact absurd (by rw [hL_sum, hL0, List.map_nil, List.sum_nil]) hf
  · obtain ⟨w₀, _, hw₀max⟩ := hmax L hL0
    exact hmain (w₀, L.length) L hL_sum hL_adm hw₀max List.countP_le_length

private lemma exists_sAdmissible_of_empty (part : σ → Fin p) {G : Finset (FreeWeyl K σ m)}
    (hGne : ∀ g ∈ G, g ≠ 0) {f : FreeWeyl K σ m} (hf : f ≠ 0)
    (hf_span : f ∈ Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m))) :
    ∃ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      f = (L.map sEval).sum ∧ ∀ t ∈ L, IsSAdmEntry part ∅ (G : Set (FreeWeyl K σ m)) hf t := by
  classical
  obtain ⟨L, hsum, hprop⟩ := Submodule.span_induction
    (p := fun z _ ↦ ∃ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      z = (L.map sEval).sum ∧ ∀ t ∈ L, t.1 ≠ 0 ∧ t.2.2 ∈ (G : Set (FreeWeyl K σ m)))
    (fun g hg ↦ ⟨[(1, 0, g)], by simp [sEval],
      fun t ht ↦ by simp only [List.mem_singleton] at ht; subst ht; exact ⟨one_ne_zero, hg⟩⟩)
    ⟨[], by simp, fun _ h ↦ by simp at h⟩
    (fun _ _ _ _ ⟨Lx, hx, hpx⟩ ⟨Ly, hy, hpy⟩ ↦ ⟨Lx ++ Ly, by simp [hx, hy], fun t ht ↦ by
      rcases List.mem_append.mp ht with h | h <;> [exact hpx t h; exact hpy t h]⟩)
    (fun D _ _ ⟨Lx, hx, hpx⟩ ↦ by
      refine ⟨Lx.flatMap fun t ↦ (weylSupport K (D * universalPbwBasis K σ t.2.1)).toList.map
        fun ζ ↦ (1 * t.1 * weylCoeff K (D * universalPbwBasis K σ t.2.1) ζ, ζ, t.2.2), ?_,
        fun t ht ↦ ?_⟩
      · rw [hx, ← one_smul K (D • _)]; exact expand_weyl_mul_list 1 D Lx
      · rcases List.mem_flatMap.mp ht with ⟨u, hu, htu⟩
        rcases List.mem_map.mp htu with ⟨ζ, hζ, rfl⟩
        exact ⟨mul_ne_zero (by simpa using (hpx u hu).1)
          ((mem_weylSupport_iff K).mp (Finset.mem_toList.mp hζ)), (hpx u hu).2⟩)
    hf_span
  exact ⟨L, hsum, fun t ht ↦
    ⟨(hprop t ht).1, (hprop t ht).2, hGne t.2.2 (hprop t ht).2, fun _ hi ↦ by simp at hi⟩⟩

/-- **Generalized Buchberger criterion (general form)**. -/
theorem isMultiGrobnerBasisFrom_of_sPoly (part : σ → Fin p) (r : Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m))
    (hGsub : (G : Set (FreeWeyl K σ m)) ⊆ N) (hGne : ∀ g ∈ G, g ≠ 0)
    (hNspan : N ≤ Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m)))
    (hprev : ∀ k : Fin p, r < k →
      IsMultiGrobnerBasisFrom K part k (Finset.univ.filter (k < ·)) N G)
    (hsPoly : ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0), ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
      MultiReduce K part r (Finset.univ.filter (r < ·)) G (sPoly K part r hg₁ hg₂) 0) :
    IsMultiGrobnerBasisFrom K part r (Finset.univ.filter (r < ·)) N G := by
  refine (isMultiGrobnerBasisFrom_iff K part r _ N G).mpr ⟨hGsub, hGne, fun f hf hfN ↦ ?_⟩
  let S := Finset.univ.filter (r < ·)
  have hrep : ∃ L : List (K × WeylMonomial σ × FreeWeyl K σ m),
      f = (L.map sEval).sum ∧ ∀ t ∈ L, IsSAdmEntry part S (G : Set (FreeWeyl K σ m)) hf t := by
    by_cases hr : r.val + 1 < p
    · let k₁ : Fin p := ⟨r.val + 1, hr⟩
      have hred : MultiReduce K part k₁ (Finset.univ.filter (k₁ < ·))
          (G : Set (FreeWeyl K σ m)) f 0 :=
        (mem_iff_multiReduce_zero_of_isMultiGrobnerBasisFrom
          (hprev k₁ (Nat.lt_succ_self r.val)) f).mp hfN
      obtain ⟨L, hL_sum, hL_prop⟩ := exists_rep_of_multiReduce hf hred
      refine ⟨L, by rw [← sub_zero f, hL_sum]; rfl, fun t ht ↦ ?_⟩
      obtain ⟨htc, htG, htg, htk, htS'⟩ := hL_prop t ht
      refine ⟨htc, htG, htg, fun i hiS ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.mem_filter.mp hiS).2) with heq | hlt
      · obtain rfl : k₁ = i := Fin.ext heq
        rcases htk with hlt | heq
        · have hbd := termBlockOrder_le_of_termLT hlt; rwa [termBlockOrder_termMulMon] at hbd
        · rw [← termBlockOrder_termMulMon part k₁ t.2.1 (leader K part k₁ htg), heq]
      · exact htS' i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · have hS_empty : S = ∅ := by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_lt]; change i.val ≤ r.val; have := i.isLt; omega
      rw [hS_empty]; exact exists_sAdmissible_of_empty part hGne hf (hNspan hfN)
  exact exists_reducer_of_isSAdmissible hsPoly hf hrep

/-- **Base step of Buchberger's criterion (`r = Fin.last p`, `S = ∅`)**. -/
theorem isMultiGrobnerBasisFrom_last (part : σ → Fin (p + 1))
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m))
    (hGsub : (G : Set (FreeWeyl K σ m)) ⊆ N) (hGne : ∀ g ∈ G, g ≠ 0)
    (hNspan : N ≤ Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m)))
    (hsPoly : ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0), ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
      MultiReduce K part (Fin.last p) ∅ G (sPoly K part (Fin.last p) hg₁ hg₂) 0) :
    IsMultiGrobnerBasisFrom K part (Fin.last p) ∅ N G := by
  have hfilter : (Finset.univ.filter (Fin.last p < ·)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; exact Fin.le_last i
  have hgb := isMultiGrobnerBasisFrom_of_sPoly part (Fin.last p) N G hGsub hGne hNspan
    (fun k hk ↦ absurd hk (not_lt_of_ge (Fin.le_last k))) (by simpa [hfilter] using hsPoly)
  rwa [hfilter] at hgb

/-- **Proposition 3.7 (`main.tex:397–404`)**. -/
theorem prop_3_7 (part : σ → Fin p) (r : Fin p) (hr : r.val + 1 < p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m))
    (hprev : ∀ k : Fin p, r < k →
      IsMultiGrobnerBasisFrom K part k (Finset.univ.filter (k < ·)) N G)
    (hsPoly : ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0), ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
      MultiReduce K part r (Finset.univ.filter (r < ·)) G (sPoly K part r hg₁ hg₂) 0) :
    IsMultiGrobnerBasisFrom K part r (Finset.univ.filter (r < ·)) N G := by
  have hk₁ := hprev ⟨r.val + 1, hr⟩ (Nat.lt_succ_self r.val)
  obtain ⟨hGsub, hGne, _⟩ := (isMultiGrobnerBasisFrom_iff K part _ _ N G).mp hk₁
  exact isMultiGrobnerBasisFrom_of_sPoly part r N G hGsub hGne
    (le_of_eq (span_eq_of_isMultiGrobnerBasisFrom hk₁).symm) hprev hsPoly

/-- **Descending Buchberger criterion** across all `r : Fin p`. -/
theorem isMultiGrobnerBasis_of_sPoly_desc [NeZero p] (part : σ → Fin p)
    (N : Submodule (WeylAlgebra K σ) (FreeWeyl K σ m)) (G : Finset (FreeWeyl K σ m))
    (hGsub : (G : Set (FreeWeyl K σ m)) ⊆ N) (hGne : ∀ g ∈ G, g ≠ 0)
    (hNspan : N ≤ Submodule.span (WeylAlgebra K σ) (G : Set (FreeWeyl K σ m)))
    (hsPoly : ∀ r : Fin p, ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0), ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
      MultiReduce K part r (Finset.univ.filter (r < ·)) G (sPoly K part r hg₁ hg₂) 0) :
    IsMultiGrobnerBasis K part N G := by
  have hdesc : ∀ d : ℕ, ∀ r : Fin p, p - r.val = d →
      IsMultiGrobnerBasisFrom K part r (Finset.univ.filter (r < ·)) N G := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hrd
      refine isMultiGrobnerBasisFrom_of_sPoly part r N G hGsub hGne hNspan ?_ (hsPoly r)
      intro k hrk
      exact ih (p - k.val) (by have := k.isLt; change r.val < k.val at hrk; omega) k rfl
  have h0 := hdesc (p - (0 : Fin p).val) 0 rfl
  have hfilter0 : (Finset.univ.filter ((0 : Fin p) < ·)) = Finset.univ.erase 0 := by
    ext i; simp [Fin.pos_iff_ne_zero]
  rw [hfilter0] at h0
  exact (isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K part N G).mpr h0
end

end SPolynomialAndCriterion

section Example38

section
variable (K : Type*) [Field K]

/-- First generator `h₁ = x₁² ∂₀ ∂₁ e₁ + x₀ x₁ ∂₀ ∂₁ e₀` from Example 3.8 (`main.tex:408`). -/
noncomputable def ex38_h1 : FreeWeyl K (Fin 2) 2 :=
  (X K (1 : Fin 2) ^ 2 * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 1 +
  (X K (0 : Fin 2) * X K 1 * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 0
/-- Definitional formula for `ex38_h1`. -/
theorem ex38_h1_def :
    ex38_h1 K = (X K (1 : Fin 2) ^ 2 * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 1 +
      (X K (0 : Fin 2) * X K 1 * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 0 := by rfl

/-- Second generator `h₂ = x₁ ∂₀² e₁ + x₀ ∂₀² e₀` from Example 3.8 (`main.tex:409`). -/
noncomputable def ex38_h2 : FreeWeyl K (Fin 2) 2 :=
  (X K (1 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 1 +
  (X K (0 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 0
/-- Definitional formula for `ex38_h2`. -/
theorem ex38_h2_def :
    ex38_h2 K = (X K (1 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 1 +
      (X K (0 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 0 := by rfl

/-- Third basis element `h₃ = x₁ ∂₀ ∂₁ e₀ - x₁ ∂₀² e₁` from Example 3.8 (`main.tex:411`). -/
noncomputable def ex38_h3 : FreeWeyl K (Fin 2) 2 :=
  (X K (1 : Fin 2) * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 0 -
  (X K (1 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 1
/-- Definitional formula for `ex38_h3`. -/
theorem ex38_h3_def :
    ex38_h3 K = (X K (1 : Fin 2) * D K 0 * D K 1) • freeWeylBasis K (Fin 2) 2 0 -
      (X K (1 : Fin 2) * D K 0 ^ 2) • freeWeylBasis K (Fin 2) 2 1 := by rfl
end

private noncomputable abbrev ex38_s (i : Fin 2) (n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single i n
private noncomputable def ex38_u1a : Term (Fin 2) 2 :=
  ((ex38_s 1 2, ex38_s 0 1 + ex38_s 1 1), 1)
private noncomputable def ex38_u1b : Term (Fin 2) 2 :=
  ((ex38_s 0 1 + ex38_s 1 1, ex38_s 0 1 + ex38_s 1 1), 0)
private noncomputable def ex38_u2a : Term (Fin 2) 2 := ((ex38_s 1 1, ex38_s 0 2), 1)
private noncomputable def ex38_u2b : Term (Fin 2) 2 := ((ex38_s 0 1, ex38_s 0 2), 0)
private noncomputable def ex38_u3a : Term (Fin 2) 2 :=
  ((ex38_s 1 1, ex38_s 0 1 + ex38_s 1 1), 0)
private noncomputable def ex38_u3b : Term (Fin 2) 2 := ((ex38_s 1 1, ex38_s 0 2), 1)

private lemma ex38_ord_eval (α β : Fin 2 →₀ ℕ) (e j : Fin 2) :
    termBlockOrder (id : Fin 2 → Fin 2) j ((α, β), e) = α j + β j := by
  rw [termBlockOrder_def, monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def]
  have hf : Finset.univ.filter (fun i : Fin 2 ↦ id i = j) = {j} := by ext i; simp
  rw [hf, Finset.sum_singleton, Finset.sum_singleton]

private lemma ex38_pair_props {K : Type*} [Field K] {f : FreeWeyl K (Fin 2) 2}
    {u v : Term (Fin 2) 2} {c : K}
    (hf_eq : f = freeTermBasis K (Fin 2) 2 u + c • freeTermBasis K (Fin 2) 2 v)
    (hne : u.2 ≠ v.2) (hc : c ≠ 0) :
    f ≠ 0 ∧ termSupport K f = {u, v} ∧
      ∀ (hf : f ≠ 0) (j : Fin 2),
        (termBlockOrder (id : Fin 2 → Fin 2) j v < termBlockOrder id j u →
          leader K id j hf = u ∧ leadingCoeff K id j hf = 1) ∧
        (termBlockOrder (id : Fin 2 → Fin 2) j u < termBlockOrder id j v →
          leader K id j hf = v ∧ leadingCoeff K id j hf = c) := by
  classical
  have huv : u ≠ v := fun h ↦ hne (congrArg Prod.snd h)
  have hc_u : termCoeff K f u = 1 := by
    rw [hf_eq, termCoeff_add, termCoeff_freeTermBasis_self, termCoeff_smul,
      termCoeff_freeTermBasis]
    simp [huv.symm]
  have hc_v : termCoeff K f v = c := by
    rw [hf_eq, termCoeff_add, termCoeff_freeTermBasis, termCoeff_smul,
      termCoeff_freeTermBasis_self]
    simp [huv]
  have hne0 : f ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by rw [← hc_u, h0, termCoeff_zero])
  have hsupp : termSupport K f = {u, v} := by
    ext w; rw [mem_termSupport_iff, hf_eq, termCoeff_add, termCoeff_smul, termCoeff_freeTermBasis,
      termCoeff_freeTermBasis, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : u = w
    · subst h1; simp [Ne.symm huv]
    · by_cases h2 : v = w
      · subst h2; simp [h1, hc]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hlead : ∀ (hf : f ≠ 0) (a b : Term (Fin 2) 2), termSupport K f = {a, b} → ∀ j,
      termBlockOrder (id : Fin 2 → Fin 2) j b < termBlockOrder id j a →
      leader K id j hf = a ∧ leadingCoeff K id j hf = termCoeff K f a := fun hf a b hs j hlt ↦ by
    have hl : leader K id j hf = a := eq_leader_of_mem_of_forall _ (by simp [hs]) fun w hw ↦ by
      rw [hs] at hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr rfl
      · obtain rfl := Finset.mem_singleton.mp hw
        rw [termBlockOrder_def, termBlockOrder_def] at hlt
        exact Or.inl ((termLT_iff id j w a).mpr (Or.inl (monLT_of_blockOrder_lt hlt)))
    exact ⟨hl, by rw [leadingCoeff_def, hl]⟩
  refine ⟨hne0, hsupp, fun hf j ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
  · simpa [hc_u] using hlead hf u v hsupp j hlt
  · simpa [hc_v] using hlead hf v u (by rw [hsupp, Finset.pair_comm]) j hlt

section
variable (K : Type*) [Field K]

private lemma ex38_h1_eq : ex38_h1 K = freeTermBasis K (Fin 2) 2 ex38_u1a +
    (1 : K) • freeTermBasis K (Fin 2) 2 ex38_u1b := by
  rw [ex38_h1_def, one_smul, freeTermBasis_eq_smul_freeWeylBasis,
    freeTermBasis_eq_smul_freeWeylBasis]
  simp only [ex38_u1a, ex38_u1b, ex38_s, universalPbwBasis_apply, XMonomial_add, DMonomial_add,
    XMonomial_single, DMonomial_single, pow_one, mul_assoc]

private lemma ex38_h2_eq : ex38_h2 K = freeTermBasis K (Fin 2) 2 ex38_u2a +
    (1 : K) • freeTermBasis K (Fin 2) 2 ex38_u2b := by
  rw [ex38_h2_def, one_smul, freeTermBasis_eq_smul_freeWeylBasis,
    freeTermBasis_eq_smul_freeWeylBasis]
  simp only [ex38_u2a, ex38_u2b, ex38_s, universalPbwBasis_apply, XMonomial_single,
    DMonomial_single, pow_one]

private lemma ex38_h3_eq : ex38_h3 K = freeTermBasis K (Fin 2) 2 ex38_u3a +
    (-1 : K) • freeTermBasis K (Fin 2) 2 ex38_u3b := by
  rw [ex38_h3_def, freeTermBasis_eq_smul_freeWeylBasis, freeTermBasis_eq_smul_freeWeylBasis]
  simp only [ex38_u3a, ex38_u3b, ex38_s, universalPbwBasis_apply, DMonomial_add, XMonomial_single,
    DMonomial_single, pow_one, mul_assoc, neg_one_smul, sub_eq_add_neg]

/-- Nonzero check for `ex38_h1`. -/
theorem ex38_h1_ne_zero : ex38_h1 K ≠ 0 :=
  (ex38_pair_props (ex38_h1_eq K) (by decide) one_ne_zero).1
/-- Nonzero check for `ex38_h2`. -/
theorem ex38_h2_ne_zero : ex38_h2 K ≠ 0 :=
  (ex38_pair_props (ex38_h2_eq K) (by decide) one_ne_zero).1
/-- Nonzero check for `ex38_h3`. -/
theorem ex38_h3_ne_zero : ex38_h3 K ≠ 0 :=
  (ex38_pair_props (ex38_h3_eq K) (by decide) (neg_ne_zero.mpr one_ne_zero)).1

private lemma ex38_ords :
    (termBlockOrder (id : Fin 2 → Fin 2) 1 ex38_u1b < termBlockOrder id 1 ex38_u1a ∧
     termBlockOrder (id : Fin 2 → Fin 2) 0 ex38_u1a < termBlockOrder id 0 ex38_u1b) ∧
    (termBlockOrder (id : Fin 2 → Fin 2) 1 ex38_u2b < termBlockOrder id 1 ex38_u2a ∧
     termBlockOrder (id : Fin 2 → Fin 2) 0 ex38_u2a < termBlockOrder id 0 ex38_u2b) ∧
    (termBlockOrder (id : Fin 2 → Fin 2) 1 ex38_u3b < termBlockOrder id 1 ex38_u3a ∧
     termBlockOrder (id : Fin 2 → Fin 2) 0 ex38_u3a < termBlockOrder id 0 ex38_u3b) := by
  simp only [ex38_u1a, ex38_u1b, ex38_u2a, ex38_u2b, ex38_u3a, ex38_u3b, ex38_s, ex38_ord_eval,
    Finsupp.add_apply, Finsupp.single_apply]; decide

private lemma ex38_leaders_1 :
    (leader K id 1 (ex38_h1_ne_zero K) = ex38_u1a ∧
      leadingCoeff K id 1 (ex38_h1_ne_zero K) = 1) ∧
    (leader K id 1 (ex38_h2_ne_zero K) = ex38_u2a ∧
      leadingCoeff K id 1 (ex38_h2_ne_zero K) = 1) ∧
    (leader K id 1 (ex38_h3_ne_zero K) = ex38_u3a ∧
      leadingCoeff K id 1 (ex38_h3_ne_zero K) = 1) :=
  ⟨((ex38_pair_props (ex38_h1_eq K) (by decide) one_ne_zero).2.2 _ 1).1 ex38_ords.1.1,
   ((ex38_pair_props (ex38_h2_eq K) (by decide) one_ne_zero).2.2 _ 1).1 ex38_ords.2.1.1,
   ((ex38_pair_props (ex38_h3_eq K) (by decide) (neg_ne_zero.mpr one_ne_zero)).2.2 _ 1).1
     ex38_ords.2.2.1⟩

private lemma ex38_leaders_0 :
    (leader K id 0 (ex38_h1_ne_zero K) = ex38_u1b ∧
      leadingCoeff K id 0 (ex38_h1_ne_zero K) = 1) ∧
    (leader K id 0 (ex38_h2_ne_zero K) = ex38_u2b ∧
      leadingCoeff K id 0 (ex38_h2_ne_zero K) = 1) ∧
    (leader K id 0 (ex38_h3_ne_zero K) = ex38_u3b ∧
      leadingCoeff K id 0 (ex38_h3_ne_zero K) = -1) :=
  ⟨((ex38_pair_props (ex38_h1_eq K) (by decide) one_ne_zero).2.2 _ 0).2 ex38_ords.1.2,
   ((ex38_pair_props (ex38_h2_eq K) (by decide) one_ne_zero).2.2 _ 0).2 ex38_ords.2.1.2,
   ((ex38_pair_props (ex38_h3_eq K) (by decide) (neg_ne_zero.mpr one_ne_zero)).2.2 _ 0).2
     ex38_ords.2.2.2⟩

private lemma ex38_sPoly_calc :
    (D K (0 : Fin 2)) • ex38_h1 K - (X K (1 : Fin 2) * D K 1) • ex38_h2 K = ex38_h3 K := by
  let x₀ := X K (0 : Fin 2); let x₁ := X K (1 : Fin 2)
  let d₀ := D K (0 : Fin 2); let d₁ := D K (1 : Fin 2)
  have h10 : d₀ * x₁ = x₁ * d₀ := D_mul_X_of_ne (by decide)
  have h01 : d₁ * x₀ = x₀ * d₁ := D_mul_X_of_ne (by decide)
  have hdd : d₁ * d₀ = d₀ * d₁ := D_mul_D 1 0; have hxx : x₁ * x₀ = x₀ * x₁ := X_mul_X 1 0
  have hd0x0 : d₀ * x₀ = x₀ * d₀ + 1 := D_mul_X_self 0
  have hd1x1 : d₁ * x₁ = x₁ * d₁ + 1 := D_mul_X_self 1
  change d₀ • ex38_h1 K - (x₁ * d₁) • ex38_h2 K = ex38_h3 K
  rw [ex38_h1_def, ex38_h2_def, ex38_h3_def, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul]
  simp only [pow_two, ← mul_assoc]
  have h1 : d₀ * x₁ * x₁ * d₀ * d₁ = x₁ * x₁ * d₀ * d₀ * d₁ := by
    rw [h10, mul_assoc x₁ d₀ x₁, h10]; simp only [← mul_assoc]
  have h2 : d₀ * x₀ * x₁ * d₀ * d₁ = x₀ * x₁ * d₀ * d₀ * d₁ + x₁ * d₀ * d₁ := by
    rw [hd0x0, add_mul, one_mul, add_mul, add_mul, mul_assoc x₀ d₀ x₁, h10]
    simp only [← mul_assoc]
  have h3 : x₁ * d₁ * x₁ * d₀ * d₀ = x₁ * x₁ * d₀ * d₀ * d₁ + x₁ * d₀ * d₀ := by
    rw [mul_assoc x₁ d₁ x₁, hd1x1, mul_add, mul_one, add_mul, add_mul, ← mul_assoc,
      mul_assoc (x₁ * x₁) d₁ d₀, hdd, ← mul_assoc, mul_assoc (x₁ * x₁ * d₀) d₁ d₀, hdd]
    simp only [← mul_assoc]
  have h4 : x₁ * d₁ * x₀ * d₀ * d₀ = x₀ * x₁ * d₀ * d₀ * d₁ := by
    rw [mul_assoc x₁ d₁ x₀, h01, ← mul_assoc, hxx, mul_assoc (x₀ * x₁) d₁ d₀, hdd,
      ← mul_assoc, mul_assoc (x₀ * x₁ * d₀) d₁ d₀, hdd]; simp only [← mul_assoc]
  rw [h1, h2, h3, h4, add_smul, add_smul]; abel

private lemma ex38_sPoly_pair (r : Fin 2) {u₁ u₂ w : Term (Fin 2) 2}
    (hl₁ : leader K id r (ex38_h1_ne_zero K) = u₁ ∧
      leadingCoeff K id r (ex38_h1_ne_zero K) = 1)
    (hl₂ : leader K id r (ex38_h2_ne_zero K) = u₂ ∧
      leadingCoeff K id r (ex38_h2_ne_zero K) = 1)
    (he : u₁.2 = u₂.2) (hw2 : u₁.2 = w.2)
    (hmax : ∀ i : Fin 2, max (u₁.1.1 i) (u₂.1.1 i) = w.1.1 i ∧
      max (u₁.1.2 i) (u₂.1.2 i) = w.1.2 i)
    (hq₁ : ∀ i : Fin 2, w.1.1 i - u₁.1.1 i = 0 ∧ w.1.2 i - u₁.1.2 i = ex38_s 0 1 i)
    (hq₂ : ∀ i : Fin 2, w.1.1 i - u₂.1.1 i = ex38_s 1 1 i ∧ w.1.2 i - u₂.1.2 i = ex38_s 1 1 i) :
    sPoly K id r (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) = ex38_h3 K := by
  have hlcm : termLcm (leader K id r (ex38_h1_ne_zero K))
      (leader K id r (ex38_h2_ne_zero K)) = some w := by
    rw [hl₁.1, hl₂.1, termLcm_eq_some_of_eq he]
    refine congrArg some (Prod.ext ?_ hw2)
    rw [monLcm_def]; exact Prod.ext (Finsupp.ext fun i ↦ (hmax i).1)
      (Finsupp.ext fun i ↦ (hmax i).2)
  have hq1 : termQuo w (leader K id r (ex38_h1_ne_zero K)) = (0, ex38_s 0 1) := by
    rw [hl₁.1, termQuo_def, monQuo_def]
    exact Prod.ext (Finsupp.ext fun i ↦ (hq₁ i).1) (Finsupp.ext fun i ↦ (hq₁ i).2)
  have hq2 : termQuo w (leader K id r (ex38_h2_ne_zero K)) = (ex38_s 1 1, ex38_s 1 1) := by
    rw [hl₂.1, termQuo_def, monQuo_def]
    exact Prod.ext (Finsupp.ext fun i ↦ (hq₂ i).1) (Finsupp.ext fun i ↦ (hq₂ i).2)
  rw [sPoly_eq_of_termLcm_some K id r _ _ hlcm, hl₁.2, hl₂.2, hq1, hq2, inv_one, one_smul,
    one_smul, universalPbwBasis_apply, universalPbwBasis_apply, XMonomial_zero,
    DMonomial_single_one, one_mul, XMonomial_single_one, DMonomial_single_one]
  exact ex38_sPoly_calc K

/-- `S₁(h₁, h₂) = h₃` (`main.tex:410`, 0-indexed `r = 1`). -/
theorem ex38_sPoly_one_eq :
    sPoly K id 1 (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) = ex38_h3 K :=
  ex38_sPoly_pair K 1 (ex38_leaders_1 K).1 (ex38_leaders_1 K).2.1 rfl rfl
    (w := ((ex38_s 1 2, ex38_s 0 2 + ex38_s 1 1), 1))
    (fun i ↦ by fin_cases i <;> simp [ex38_u1a, ex38_u2a, ex38_s])
    (fun i ↦ by fin_cases i <;> simp [ex38_u1a, ex38_s])
    (fun i ↦ by fin_cases i <;> simp [ex38_u2a, ex38_s])

/-- `S₀(h₁, h₂) = h₃` (`main.tex:415`, 0-indexed `r = 0`). -/
theorem ex38_sPoly_zero_eq :
    sPoly K id 0 (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) = ex38_h3 K :=
  ex38_sPoly_pair K 0 (ex38_leaders_0 K).1 (ex38_leaders_0 K).2.1 rfl rfl
    (w := ((ex38_s 0 1 + ex38_s 1 1, ex38_s 0 2 + ex38_s 1 1), 0))
    (fun i ↦ by fin_cases i <;> simp [ex38_u1b, ex38_u2b, ex38_s])
    (fun i ↦ by fin_cases i <;> simp [ex38_u1b, ex38_s])
    (fun i ↦ by fin_cases i <;> simp [ex38_u2b, ex38_s])

private lemma ex38_sPoly_reduce_all (r : Fin 2) (S : Finset (Fin 2))
    (G : Finset (FreeWeyl K (Fin 2) 2))
    (hG : G = by classical exact {ex38_h1 K, ex38_h2 K, ex38_h3 K})
    (h12 : sPoly K id r (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) = ex38_h3 K)
    (hl1 : (leader K id r (ex38_h1_ne_zero K)).2 ≠ (leader K id r (ex38_h3_ne_zero K)).2)
    (hl2 : (leader K id r (ex38_h2_ne_zero K)).2 ≠ (leader K id r (ex38_h3_ne_zero K)).2) :
    ∀ g₁ ∈ G, ∀ (hg₁ : g₁ ≠ 0), ∀ g₂ ∈ G, ∀ (hg₂ : g₂ ≠ 0),
      MultiReduce K id r S (G : Set (FreeWeyl K (Fin 2) 2)) (sPoly K id r hg₁ hg₂) 0 := by
  classical
  have hh3 : ex38_h3 K ∈ (G : Set _) := by rw [hG]; simp
  intro g₁ hg₁G hg₁ g₂ hg₂G hg₂; rw [hG] at hg₁G hg₂G
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg₁G hg₂G
  rcases hg₁G with rfl | rfl | rfl <;> rcases hg₂G with rfl | rfl | rfl
  · rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [show sPoly K id r hg₁ hg₂ = sPoly K id r (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) from
      rfl, h12]
    exact multiReduce_self_zero K id r S hh3 (ex38_h3_ne_zero K)
  · rw [sPoly_eq_zero_of_snd_ne K id r hg₁ hg₂ hl1]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [sPoly_neg, multiReduce_neg_zero_iff, show sPoly K id r hg₂ hg₁ =
      sPoly K id r (ex38_h1_ne_zero K) (ex38_h2_ne_zero K) from rfl, h12]
    exact multiReduce_self_zero K id r S hh3 (ex38_h3_ne_zero K)
  · rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [sPoly_eq_zero_of_snd_ne K id r hg₁ hg₂ hl2]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [sPoly_eq_zero_of_snd_ne K id r hg₁ hg₂ hl1.symm]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [sPoly_eq_zero_of_snd_ne K id r hg₁ hg₂ hl2.symm]; exact multiReduce_refl _ _ _ _ _ 0
  · rw [sPoly_self]; exact multiReduce_refl _ _ _ _ _ 0

/-- `{h₁, h₂, h₃}` is a `<₁`-Gröbner basis of `span {h₁, h₂}` (`main.tex:412`). -/
theorem ex38_isMultiGrobnerBasisFrom_one :
    IsMultiGrobnerBasisFrom K (id : Fin 2 → Fin 2) 1 ∅
      (Submodule.span (WeylAlgebra K (Fin 2)) {ex38_h1 K, ex38_h2 K})
      (by classical exact {ex38_h1 K, ex38_h2 K, ex38_h3 K}) := by
  classical
  let N := Submodule.span (WeylAlgebra K (Fin 2)) {ex38_h1 K, ex38_h2 K}
  let G : Finset (FreeWeyl K (Fin 2) 2) := {ex38_h1 K, ex38_h2 K, ex38_h3 K}
  have hh3_mem : ex38_h3 K ∈ N := by rw [← ex38_sPoly_one_eq K]; exact sPoly_mem_span K id 1 _ _
  have hGsub : (G : Set (FreeWeyl K (Fin 2) 2)) ⊆ N := fun g hg ↦ by
    simp only [G, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl <;> [exact Submodule.subset_span (Set.mem_insert _ _);
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl); exact hh3_mem]
  have hGne : ∀ g ∈ G, g ≠ 0 := fun g hg ↦ by
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl <;>
      [exact ex38_h1_ne_zero K; exact ex38_h2_ne_zero K; exact ex38_h3_ne_zero K]
  have ⟨hl1, hl2, hl3⟩ := ex38_leaders_1 K
  refine isMultiGrobnerBasisFrom_last id N G hGsub hGne (Submodule.span_mono fun _ hx ↦ by
    rcases hx with rfl | rfl <;> simp [G]) ?_
  exact ex38_sPoly_reduce_all K 1 ∅ G rfl (ex38_sPoly_one_eq K)
    (by rw [hl1.1, hl3.1]; decide) (by rw [hl2.1, hl3.1]; decide)

/-- **Example 3.8 (`main.tex:416`)**: `{h₁, h₂, h₃}` is a generalized Gröbner basis. -/
theorem ex38_isMultiGrobnerBasis :
    IsMultiGrobnerBasis K (id : Fin 2 → Fin 2)
      (Submodule.span (WeylAlgebra K (Fin 2)) {ex38_h1 K, ex38_h2 K})
      (by classical exact {ex38_h1 K, ex38_h2 K, ex38_h3 K}) := by
  classical
  let N := Submodule.span (WeylAlgebra K (Fin 2)) {ex38_h1 K, ex38_h2 K}
  let G : Finset (FreeWeyl K (Fin 2) 2) := {ex38_h1 K, ex38_h2 K, ex38_h3 K}
  have hf0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = Finset.univ.erase 0 := by
    ext i; simp [Fin.pos_iff_ne_zero]
  have hf1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]; exact Fin.le_last i
  have ⟨hl1, hl2, hl3⟩ := ex38_leaders_0 K
  have h0 : IsMultiGrobnerBasisFrom K id 0 (Finset.univ.filter ((0 : Fin 2) < ·)) N G := by
    refine prop_3_7 id 0 (by decide) N G (fun k hk ↦ ?_) ?_
    · have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; rw [hf1]; exact ex38_isMultiGrobnerBasisFrom_one K
    · exact ex38_sPoly_reduce_all K 0 _ G rfl (ex38_sPoly_zero_eq K)
        (by rw [hl1.1, hl3.1]; decide) (by rw [hl2.1, hl3.1]; decide)
  rw [hf0] at h0; exact (isMultiGrobnerBasis_iff_isMultiGrobnerBasisFrom_zero K id N G).mpr h0

/-- `ex38_h2` is NOT `<₀`-reduced with respect to `ex38_h3` (`main.tex:418`). -/
theorem ex38_not_isMultiReducedFor_zero_empty :
    ¬ IsMultiReducedFor K (id : Fin 2 → Fin 2) 0 ∅ (ex38_h2 K) (ex38_h3 K) := by
  rw [isMultiReducedFor_iff]; intro hred
  have hsupp2 := (ex38_pair_props (ex38_h2_eq K) (by decide) one_ne_zero).2.1
  have hw : leader K id 0 (ex38_h3_ne_zero K) ∈ termSupport K (ex38_h2 K) := by
    rw [(ex38_leaders_0 K).2.2.1, hsupp2]; exact Finset.mem_insert_self _ _
  obtain ⟨_, hi, _⟩ := hred (ex38_h3_ne_zero K) (ex38_h2_ne_zero K) _ hw (termDivides_refl _)
  simp at hi

/-- `ex38_h2` IS `(<₀, <₁)`-reduced with respect to `ex38_h3` (`main.tex:418–420`). -/
theorem ex38_isMultiReducedFor_zero_singleton :
    IsMultiReducedFor K (id : Fin 2 → Fin 2) 0 {1} (ex38_h2 K) (ex38_h3 K) := by
  rw [isMultiReducedFor_iff]; intro hg hf w hw hdiv
  have h2 := ex38_pair_props (ex38_h2_eq K) (by decide) one_ne_zero
  rw [h2.2.1] at hw; rw [leader_congr id 0 rfl hg (ex38_h3_ne_zero K),
    (ex38_leaders_0 K).2.2.1] at hdiv
  rcases Finset.mem_insert.mp hw with rfl | hw
  · refine ⟨1, Finset.mem_singleton_self 1, ?_⟩
    have hq0 : termQuo ex38_u2a ex38_u3b = 0 := by
      have : ex38_u2a = ex38_u3b := rfl
      rw [this, ← termQuo_termMulMon 0 ex38_u3b, zero_termMulMon]
    rw [leader_congr id 0 rfl hg (ex38_h3_ne_zero K), (ex38_leaders_0 K).2.2.1, hq0,
      monBlockOrder_zero, zero_add, leader_congr id 1 rfl hg (ex38_h3_ne_zero K),
      (ex38_leaders_1 K).2.2.1, leader_congr id 1 rfl hf (ex38_h2_ne_zero K),
      (ex38_leaders_1 K).2.1.1]
    simp only [ex38_u2a, ex38_u3a, ex38_s, ex38_ord_eval, Finsupp.add_apply,
      Finsupp.single_apply]; decide
  · rw [Finset.mem_singleton.mp hw, termDivides_iff] at hdiv; exact absurd hdiv.1 (by decide)
end

end Example38

end Papers.arxiv_2404_02069
