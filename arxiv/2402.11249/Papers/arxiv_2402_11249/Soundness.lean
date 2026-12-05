module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Kozhemiachenko and Liubov
   Vashentseva, "Non-contingecy in a paraconsistent setting", arXiv:2402.11249 (v1),
   https://arxiv.org/abs/2402.11249 (DOI: https://doi.org/10.1093/jigpal/jzac081). Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11249.Defs

/-!
# Soundness and Branch Realisation for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$

Formalization of Section 3 of the paper: soundness of the analytic cut calculus
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ with respect to Belnapian non-contingency
frame semantics, the subformula property for proof trees, canonical branch model realisation for
complete open branches, world-label relabelling invariance, and the two worked proof examples
(a closed derivation of $\blacktriangle p \vdash \blacktriangle \neg p$ and the three-world
countermodel to $\blacktriangle(q \vee \neg q)$).

## Main declarations

- `ParaconsistentModal.linearRule_realises`, `ParaconsistentModal.branchRule_realises`,
  `ParaconsistentModal.not_realises_of_branchClosed`,
  `ParaconsistentModal.cutTree_not_isClosed_of_realises`,
  `ParaconsistentModal.provable_not_realisable`, `ParaconsistentModal.afde_soundness`:
  rule-by-rule semantic preservation and soundness of
  $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$.
- `ParaconsistentModal.linearRule_subformula`, `ParaconsistentModal.branchRule_subformula`,
  `ParaconsistentModal.cutTree_entryAppears_subformula`,
  `ParaconsistentModal.afde_subformula_property`,
  `ParaconsistentModal.afde_closed_subformula_property`:
  downward subformula invariant and the subformula property for proof trees.
- `ParaconsistentModal.CompleteOpenBranch.branchAssignment`,
  `ParaconsistentModal.CompleteOpenBranch.sat_fals_of_mem_branchModel`,
  `ParaconsistentModal.CompleteOpenBranch.realisesSet_branchModel`:
  canonical branch assignment and model realisation for complete open branches.
- `ParaconsistentModal.BranchEntry.mapWorlds`, `ParaconsistentModal.CutTree.mapWorlds`,
  `ParaconsistentModal.provable_pair_iff_provableSequent`:
  world-label renaming invariance for branches and proof trees.
- `ParaconsistentModal.example_goodProof`, `ParaconsistentModal.badProofRel`,
  `ParaconsistentModal.badProofValPlus`, `ParaconsistentModal.badProofValMinus`,
  `ParaconsistentModal.example_badProof_countermodel`,
  `ParaconsistentModal.example_badProof_not_validFormulaOnFrame`,
  `ParaconsistentModal.example_badProof_not_provable`,
  `ParaconsistentModal.example_badProof_not_provableSequent`:
  worked closed derivation of $\blacktriangle p \vdash \blacktriangle \neg p$ and the
  three-world countermodel refuting $\blacktriangle(q \vee \neg q)$.

## Source correspondence

- `main.tex` (`\label{fig:goodproof}`, `\label{fig:badproof}`,
  `\label{fig:badproofexample}`): `example_goodProof`, `badProofRel`, `badProofValPlus`,
  `badProofValMinus`, `example_badProof_countermodel`,
  `example_badProof_not_validFormulaOnFrame`, `example_badProof_not_provable`,
  `example_badProof_not_provableSequent`.
- `main.tex` (`\label{AFDEsoundness}`): `linearRule_realises`,
  `branchRule_realises`, `not_realises_of_branchClosed`, `cutTree_not_isClosed_of_realises`,
  `provable_not_realisable`, `afde_soundness`.
- `main.tex` (`\label{subformulaproperty}`):
  `linearRule_subformula`, `branchRule_subformula`, `cutTree_entryAppears_subformula`,
  `afde_subformula_property`, `afde_closed_subformula_property`.
- `main.tex` (`\label{branchrealisation}`, first half of
  `\label{AFDEcompleteness}`): `CompleteOpenBranch.branchAssignment`,
  `CompleteOpenBranch.sat_fals_of_mem_branchModel`,
  `CompleteOpenBranch.realisesSet_branchModel`.

-/

@[expose] public section

namespace Papers.arxiv_2402_11249

namespace ParaconsistentModal

section Soundness
universe u w
variable {α : Type u}

private lemma realises_append_iff {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {B Δ : List (BranchEntry α)} :
    Realises R vPlus vMinus I (B ++ Δ) ↔
      Realises R vPlus vMinus I B ∧ Realises R vPlus vMinus I Δ := by
  simp only [realises_iff, List.mem_append, or_imp, forall_and]

private lemma realises_update_of_freshIn {W : Type w} {R : SetRel W W}
    {vPlus vMinus : α → Set W} {I : ℕ → W} {B : List (BranchEntry α)} {w : ℕ} (u : W)
    (hB : Realises R vPlus vMinus I B) (hw : FreshIn B w) :
    Realises R vPlus vMinus (Function.update I w u) B := by
  rw [realises_iff]
  intro e he
  have hne : ¬ e.mentions w := fun hm ↦ hw (occursIn_iff.mpr ⟨e, he, hm⟩)
  have hsat := realises_iff.mp hB e he
  cases e with
  | form w' φ v =>
    rw [BranchEntry.mentions_form_iff] at hne
    cases v <;>
      simpa only [BranchEntry.satOn_form_t, BranchEntry.satOn_form_f,
        BranchEntry.satOn_form_tBar, BranchEntry.satOn_form_fBar,
        Function.update_of_ne (Ne.symm hne)] using hsat
  | rel w₁ w₂ =>
    rw [BranchEntry.mentions_rel_iff, not_or] at hne
    simpa only [BranchEntry.satOn_rel, Function.update_of_ne (Ne.symm hne.1),
      Function.update_of_ne (Ne.symm hne.2)] using hsat

private lemma ne_of_mem_of_freshIn {B : List (BranchEntry α)} {w₁ w₂ : ℕ} {e : BranchEntry α}
    (he : e ∈ B) (hm : e.mentions w₁) (hf : FreshIn B w₂) : w₁ ≠ w₂ := by
  intro h; subst h; exact hf (occursIn_iff.mpr ⟨e, he, hm⟩)

private lemma satOn_triT {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {wᵢ wⱼ : ℕ} {φ : TriFormula α} {v : ValLabel}
    (ht : φ.tri.Sat R vPlus vMinus (I wᵢ)) (hfBar : ¬ φ.tri.Fals R vPlus vMinus (I wᵢ))
    (hrel : (I wᵢ, I wⱼ) ∈ R) (hv : (BranchEntry.form wⱼ φ v).SatOn R vPlus vMinus I) :
    (BranchEntry.form wⱼ φ v.conj.inv).SatOn R vPlus vMinus I := by
  have hsucc := t2_iff.mp (TriFormula.sat_tri.mp ht).2 hrel
  have hnof3 : ¬ (φ.Sat R vPlus vMinus (I wⱼ) ∧ φ.Fals R vPlus vMinus (I wⱼ)) := fun hsf ↦
    hfBar (TriFormula.fals_tri.mpr
      (.inr (.inr (f3_iff.mpr ⟨I wⱼ, I wⱼ, hrel, hrel, hsf.1, hsf.2⟩))))
  cases v with
  | t =>
    rw [ValLabel.conj_t, ValLabel.inv_tBar, BranchEntry.satOn_form_fBar]
    exact fun hf ↦ hnof3 ⟨BranchEntry.satOn_form_t.mp hv, hf⟩
  | f =>
    rw [ValLabel.conj_f, ValLabel.inv_fBar, BranchEntry.satOn_form_tBar]
    exact fun hs ↦ hnof3 ⟨hs, BranchEntry.satOn_form_f.mp hv⟩
  | tBar =>
    rw [ValLabel.conj_tBar, ValLabel.inv_t, BranchEntry.satOn_form_f]
    exact hsucc.resolve_left (BranchEntry.satOn_form_tBar.mp hv)
  | fBar =>
    rw [ValLabel.conj_fBar, ValLabel.inv_f, BranchEntry.satOn_form_t]
    exact hsucc.resolve_right (BranchEntry.satOn_form_fBar.mp hv)

private lemma satOn_triT' {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {wᵢ w₁ w₂ : ℕ} {φ : TriFormula α} {v : ValLabel}
    (ht : φ.tri.Sat R vPlus vMinus (I wᵢ))
    (hrel₁ : (I wᵢ, I w₁) ∈ R) (hrel₂ : (I wᵢ, I w₂) ∈ R)
    (hv₁ : (BranchEntry.form w₁ φ v).SatOn R vPlus vMinus I)
    (hv₂ : (BranchEntry.form w₁ φ v.conj.inv).SatOn R vPlus vMinus I) :
    (BranchEntry.form w₂ φ v).SatOn R vPlus vMinus I ∧
      (BranchEntry.form w₂ φ v.conj.inv).SatOn R vPlus vMinus I := by
  have ht1 := t1_iff.mp (TriFormula.sat_tri.mp ht).1
  have h12 := ht1 hrel₁ hrel₂
  have h21 := ht1 hrel₂ hrel₁
  cases v with
  | t =>
    simp only [ValLabel.conj_t, ValLabel.inv_tBar, BranchEntry.satOn_form_t,
      BranchEntry.satOn_form_fBar] at hv₁ hv₂ ⊢
    exact ⟨h12.1 hv₁, fun hf ↦ hv₂ (h21.2 hf)⟩
  | f =>
    simp only [ValLabel.conj_f, ValLabel.inv_fBar, BranchEntry.satOn_form_f,
      BranchEntry.satOn_form_tBar] at hv₁ hv₂ ⊢
    exact ⟨h12.2 hv₁, fun hs ↦ hv₂ (h21.1 hs)⟩
  | tBar =>
    simp only [ValLabel.conj_tBar, ValLabel.inv_t, BranchEntry.satOn_form_tBar,
      BranchEntry.satOn_form_f] at hv₁ hv₂ ⊢
    exact ⟨fun hs ↦ hv₁ (h21.1 hs), h12.2 hv₂⟩
  | fBar =>
    simp only [ValLabel.conj_fBar, ValLabel.inv_f, BranchEntry.satOn_form_fBar,
      BranchEntry.satOn_form_t] at hv₁ hv₂ ⊢
    exact ⟨fun hf ↦ hv₁ (h21.2 hf), h12.1 hv₂⟩

private lemma exists_triB_witness {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {w₀ : W} {φ : TriFormula α}
    (ht : φ.tri.Sat R vPlus vMinus w₀) (hf : φ.tri.Fals R vPlus vMinus w₀) :
    ∃ u₁ u₂ : W, (w₀, u₁) ∈ R ∧ (w₀, u₂) ∈ R ∧
      φ.Sat R vPlus vMinus u₁ ∧ φ.Fals R vPlus vMinus u₂ := by
  have ht1 := t1_iff.mp (TriFormula.sat_tri.mp ht).1
  rcases TriFormula.fals_tri.mp hf with hf1 | hf2 | hf3
  · obtain ⟨u₁, u₂, hu₁, hu₂, hs₁, hns₂⟩ := f1_iff.mp hf1
    exact absurd ((ht1 hu₁ hu₂).1 hs₁) hns₂
  · obtain ⟨u₁, u₂, hu₁, hu₂, hft₁, hnf₂⟩ := f2_iff.mp hf2
    exact absurd ((ht1 hu₁ hu₂).2 hft₁) hnf₂
  · exact f3_iff.mp hf3

private lemma sat_fals_of_triB {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {w₀ u : W} {φ : TriFormula α}
    (ht : φ.tri.Sat R vPlus vMinus w₀) (hf : φ.tri.Fals R vPlus vMinus w₀)
    (hu : (w₀, u) ∈ R) : φ.Sat R vPlus vMinus u ∧ φ.Fals R vPlus vMinus u := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hs₁, hf₂⟩ := exists_triB_witness ht hf
  have ht1 := t1_iff.mp (TriFormula.sat_tri.mp ht).1
  exact ⟨(ht1 hu₁ hu).1 hs₁, (ht1 hu₂ hu).2 hf₂⟩

private lemma not_sat_fals_of_triN {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {w₀ u : W} {φ : TriFormula α}
    (htBar : ¬ φ.tri.Sat R vPlus vMinus w₀) (hfBar : ¬ φ.tri.Fals R vPlus vMinus w₀)
    (hu : (w₀, u) ∈ R) : ¬ φ.Sat R vPlus vMinus u ∧ ¬ φ.Fals R vPlus vMinus u := by
  have h1 : ¬ f1 R (fun x ↦ φ.Sat R vPlus vMinus x) w₀ := fun h ↦
    hfBar (TriFormula.fals_tri.mpr (.inl h))
  have h2 : ¬ f2 R (fun x ↦ φ.Fals R vPlus vMinus x) w₀ := fun h ↦
    hfBar (TriFormula.fals_tri.mpr (.inr (.inl h)))
  have h3 : ¬ f3 R (fun x ↦ φ.Sat R vPlus vMinus x) (fun x ↦ φ.Fals R vPlus vMinus x) w₀ :=
    fun h ↦ hfBar (TriFormula.fals_tri.mpr (.inr (.inr h)))
  refine ⟨fun hsu ↦ htBar (TriFormula.sat_tri.mpr ?_), fun hfu ↦ htBar (TriFormula.sat_tri.mpr ?_)⟩
  · refine ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ⟨fun _ ↦ ?_, fun hf₁ ↦ ?_⟩,
        t2_iff.mpr fun u₁ hu₁ ↦ .inl ?_⟩
    · by_contra hns₂; exact h1 (f1_iff.mpr ⟨u, u₂, hu, hu₂, hsu, hns₂⟩)
    · exact False.elim (h3 (f3_iff.mpr ⟨u, u₁, hu, hu₁, hsu, hf₁⟩))
    · by_contra hns₁; exact h1 (f1_iff.mpr ⟨u, u₁, hu, hu₁, hsu, hns₁⟩)
  · refine ⟨t1_iff.mpr fun u₁ u₂ hu₁ hu₂ ↦ ⟨fun hs₁ ↦ ?_, fun _ ↦ ?_⟩,
        t2_iff.mpr fun u₁ hu₁ ↦ .inr ?_⟩
    · exact False.elim (h3 (f3_iff.mpr ⟨u₁, u, hu₁, hu, hs₁, hfu⟩))
    · by_contra hnf₂; exact h2 (f2_iff.mpr ⟨u, u₂, hu, hu₂, hfu, hnf₂⟩)
    · by_contra hnf₁; exact h2 (f2_iff.mpr ⟨u, u₁, hu, hu₁, hfu, hnf₁⟩)

/-- Every linear inference rule of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ preserves
realisability of branches. -/
theorem linearRule_realises {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {B Δ : List (BranchEntry α)}
    (hR : Realises R vPlus vMinus I B) (hr : LinearRule B Δ) :
    ∃ I' : ℕ → W, Realises R vPlus vMinus I' (B ++ Δ) := by
  have hmem : ∀ {e : BranchEntry α}, e ∈ B → e.SatOn R vPlus vMinus I :=
    fun he ↦ realises_iff.mp hR _ he
  cases hr with
  | negT h | negF h | negTBar h | negFBar h =>
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simpa using hmem h⟩⟩
  | andT h =>
    have hs := TriFormula.sat_and.mp (BranchEntry.satOn_form_t.mp (hmem h))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hs]⟩⟩
  | andFLeft h1 h2 =>
    have hf := TriFormula.fals_and.mp (BranchEntry.satOn_form_f.mp (hmem h1))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hf.resolve_left (BranchEntry.satOn_form_fBar.mp (hmem h2))]⟩⟩
  | andFRight h1 h2 =>
    have hf := TriFormula.fals_and.mp (BranchEntry.satOn_form_f.mp (hmem h1))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hf.resolve_right (BranchEntry.satOn_form_fBar.mp (hmem h2))]⟩⟩
  | andTBarLeft h1 h2 =>
    have hns := not_and.mp (TriFormula.sat_and.not.mp (BranchEntry.satOn_form_tBar.mp (hmem h1)))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hns (BranchEntry.satOn_form_t.mp (hmem h2))]⟩⟩
  | andTBarRight h1 h2 =>
    have hns := not_and.mp (TriFormula.sat_and.not.mp (BranchEntry.satOn_form_tBar.mp (hmem h1)))
    have hns₁ : ¬ _ := fun h ↦ hns h (BranchEntry.satOn_form_t.mp (hmem h2))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hns₁]⟩⟩
  | andFBar h =>
    have hnf := not_or.mp (TriFormula.fals_and.not.mp (BranchEntry.satOn_form_fBar.mp (hmem h)))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hnf]⟩⟩
  | orTLeft h1 h2 =>
    have hs := TriFormula.sat_or.mp (BranchEntry.satOn_form_t.mp (hmem h1))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hs.resolve_left (BranchEntry.satOn_form_tBar.mp (hmem h2))]⟩⟩
  | orTRight h1 h2 =>
    have hs := TriFormula.sat_or.mp (BranchEntry.satOn_form_t.mp (hmem h1))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hs.resolve_right (BranchEntry.satOn_form_tBar.mp (hmem h2))]⟩⟩
  | orF h =>
    have hf := TriFormula.fals_or.mp (BranchEntry.satOn_form_f.mp (hmem h))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hf]⟩⟩
  | orTBar h =>
    have hns := not_or.mp (TriFormula.sat_or.not.mp (BranchEntry.satOn_form_tBar.mp (hmem h)))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hns]⟩⟩
  | orFBarLeft h1 h2 =>
    have hnf := not_and.mp (TriFormula.fals_or.not.mp (BranchEntry.satOn_form_fBar.mp (hmem h1)))
    exact ⟨I, realises_append_iff.mpr
      ⟨hR, by simp [hnf (BranchEntry.satOn_form_f.mp (hmem h2))]⟩⟩
  | orFBarRight h1 h2 =>
    have hnf := not_and.mp (TriFormula.fals_or.not.mp (BranchEntry.satOn_form_fBar.mp (hmem h1)))
    have hnf₁ : ¬ _ := fun h ↦ hnf h (BranchEntry.satOn_form_f.mp (hmem h2))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hnf₁]⟩⟩
  | triT h1 h2 hrel hv =>
    have hc := satOn_triT (BranchEntry.satOn_form_t.mp (hmem h1))
      (BranchEntry.satOn_form_fBar.mp (hmem h2)) (BranchEntry.satOn_rel.mp (hmem hrel)) (hmem hv)
    refine ⟨I, realises_append_iff.mpr ⟨hR, ?_⟩⟩
    simpa only [realises_iff, List.mem_singleton, forall_eq] using hc
  | triT' h1 _ hrel1 hrel2 hv1 hv2 =>
    have hc := satOn_triT' (BranchEntry.satOn_form_t.mp (hmem h1))
      (BranchEntry.satOn_rel.mp (hmem hrel1)) (BranchEntry.satOn_rel.mp (hmem hrel2))
      (hmem hv1) (hmem hv2)
    refine ⟨I, realises_append_iff.mpr ⟨hR, ?_⟩⟩
    simp only [realises_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact hc
  | triB h1 h2 hrel =>
    have hsf := sat_fals_of_triB (BranchEntry.satOn_form_t.mp (hmem h1))
      (BranchEntry.satOn_form_f.mp (hmem h2)) (BranchEntry.satOn_rel.mp (hmem hrel))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hsf]⟩⟩
  | @triBPlus wᵢ wₖ φ h1 h2 hfresh =>
    obtain ⟨u₁, _, hu₁, _, _⟩ := exists_triB_witness
      (BranchEntry.satOn_form_t.mp (hmem h1)) (BranchEntry.satOn_form_f.mp (hmem h2))
    have hsf := sat_fals_of_triB (BranchEntry.satOn_form_t.mp (hmem h1))
      (BranchEntry.satOn_form_f.mp (hmem h2)) hu₁
    have hne : wᵢ ≠ wₖ := ne_of_mem_of_freshIn h1 (BranchEntry.mentions_form_iff.mpr rfl) hfresh
    let I' := Function.update I wₖ u₁
    have hI' := realises_update_of_freshIn u₁ hR hfresh
    refine ⟨I', realises_append_iff.mpr ⟨hI', ?_⟩⟩
    simp [I', Function.update_of_ne hne u₁ I, hu₁, hsf]
  | triN h1 h2 hrel =>
    have hnsf := not_sat_fals_of_triN (BranchEntry.satOn_form_tBar.mp (hmem h1))
      (BranchEntry.satOn_form_fBar.mp (hmem h2)) (BranchEntry.satOn_rel.mp (hmem hrel))
    exact ⟨I, realises_append_iff.mpr ⟨hR, by simp [hnsf]⟩⟩
  | @triNPlus wᵢ wₖ φ h1 h2 hfresh =>
    have htBar := BranchEntry.satOn_form_tBar.mp (hmem h1)
    have hfBar := BranchEntry.satOn_form_fBar.mp (hmem h2)
    have hex : ∃ u : W, (I wᵢ, u) ∈ R := by
      by_contra hnone; rw [not_exists] at hnone
      exact htBar (TriFormula.sat_tri.mpr ⟨t1_iff.mpr fun _ _ hu _ ↦ False.elim (hnone _ hu),
        t2_iff.mpr fun _ hu ↦ False.elim (hnone _ hu)⟩)
    obtain ⟨u, hu⟩ := hex
    have hnsf := not_sat_fals_of_triN htBar hfBar hu
    have hne : wᵢ ≠ wₖ := ne_of_mem_of_freshIn h1 (BranchEntry.mentions_form_iff.mpr rfl) hfresh
    let I' := Function.update I wₖ u
    have hI' := realises_update_of_freshIn u hR hfresh
    refine ⟨I', realises_append_iff.mpr ⟨hI', ?_⟩⟩
    simp [I', Function.update_of_ne hne u I, hu, hnsf]

private lemma exists_triF_witness {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {w₀ : W} {φ : TriFormula α}
    (hf : φ.tri.Fals R vPlus vMinus w₀) (htBar : ¬ φ.tri.Sat R vPlus vMinus w₀) :
    (∃ u₁ u₂ : W, (w₀, u₁) ∈ R ∧ (w₀, u₂) ∈ R ∧
      φ.Sat R vPlus vMinus u₁ ∧ ¬ φ.Sat R vPlus vMinus u₂) ∨
    (∃ u₁ u₂ : W, (w₀, u₁) ∈ R ∧ (w₀, u₂) ∈ R ∧
      φ.Fals R vPlus vMinus u₁ ∧ ¬ φ.Fals R vPlus vMinus u₂) := by
  classical
  rcases TriFormula.fals_tri.mp hf with hf1 | hf2 | hf3
  · exact .inl (f1_iff.mp hf1)
  · exact .inr (f2_iff.mp hf2)
  · obtain ⟨u₁, u₂, hu₁, hu₂, hs₁, _⟩ := f3_iff.mp hf3
    rw [TriFormula.sat_tri, not_and] at htBar
    by_cases ht1 : t1 R (fun x ↦ φ.Sat R vPlus vMinus x) (fun x ↦ φ.Fals R vPlus vMinus x) w₀
    · have hnt2 := htBar ht1
      rw [t2_iff, not_forall] at hnt2; obtain ⟨v, hv⟩ := hnt2; rw [not_imp, not_or] at hv
      exact .inl ⟨u₁, v, hu₁, hv.1, hs₁, hv.2.1⟩
    · rw [t1_iff, not_forall] at ht1; obtain ⟨v₁, ht1⟩ := ht1
      rw [not_forall] at ht1; obtain ⟨v₂, ht1⟩ := ht1
      rw [not_imp] at ht1; obtain ⟨hv₁, ht1⟩ := ht1
      rw [not_imp] at ht1; obtain ⟨hv₂, hbad⟩ := ht1
      rcases not_and_or.mp hbad with hsat | hfals
      · rw [not_imp] at hsat; exact .inl ⟨v₁, v₂, hv₁, hv₂, hsat⟩
      · rw [not_imp] at hfals; exact .inr ⟨v₁, v₂, hv₁, hv₂, hfals⟩

private lemma realises_update2_of_freshIn {W : Type w} {R : SetRel W W}
    {vPlus vMinus : α → Set W} {I : ℕ → W} {B : List (BranchEntry α)}
    {wᵢ w₁ w₂ : ℕ} (u₁ u₂ : W) (hR : Realises R vPlus vMinus I B)
    (hne₁ : wᵢ ≠ w₁) (hne₂ : wᵢ ≠ w₂) (hne12 : w₁ ≠ w₂)
    (hf1 : FreshIn B w₁) (hf2 : FreshIn B w₂) :
    let I' := Function.update (Function.update I w₁ u₁) w₂ u₂
    Realises R vPlus vMinus I' B ∧ I' wᵢ = I wᵢ ∧ I' w₁ = u₁ ∧ I' w₂ = u₂ := by
  have hB₁ := realises_update_of_freshIn u₁ hR hf1
  have hB₂ := realises_update_of_freshIn u₂ hB₁ hf2
  exact ⟨hB₂, by simp [Function.update_of_ne hne₂, Function.update_of_ne hne₁],
    by simp [Function.update_of_ne hne12], Function.update_self w₂ u₂ (Function.update I w₁ u₁)⟩

/-- Every branching rule of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$ preserves
realisability along at least one child branch. -/
theorem branchRule_realises {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {B Δ₁ Δ₂ : List (BranchEntry α)}
    (hR : Realises R vPlus vMinus I B) (hr : BranchRule B Δ₁ Δ₂) :
    (∃ I' : ℕ → W, Realises R vPlus vMinus I' (B ++ Δ₁)) ∨
      (∃ I' : ℕ → W, Realises R vPlus vMinus I' (B ++ Δ₂)) := by
  classical
  cases hr with
  | @analyticCut w φ v _ _ =>
    by_cases hsat : (BranchEntry.form w φ v).SatOn R vPlus vMinus I
    · exact .inl ⟨I, realises_append_iff.mpr ⟨hR, by simp [hsat]⟩⟩
    · exact .inr ⟨I, realises_append_iff.mpr
        ⟨hR, by simp [BranchEntry.satOn_form_conj_iff.mpr hsat]⟩⟩
  | @triF wᵢ w₁ w₂ φ hf htBar hfresh1 hfresh2 hne12 =>
    have hf' := BranchEntry.satOn_form_f.mp (realises_iff.mp hR _ hf)
    have htBar' := BranchEntry.satOn_form_tBar.mp (realises_iff.mp hR _ htBar)
    have hne₁ : wᵢ ≠ w₁ := ne_of_mem_of_freshIn hf (BranchEntry.mentions_form_iff.mpr rfl) hfresh1
    have hne₂ : wᵢ ≠ w₂ := ne_of_mem_of_freshIn hf (BranchEntry.mentions_form_iff.mpr rfl) hfresh2
    rcases exists_triF_witness hf' htBar' with
      ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩ | ⟨u₁, u₂, hu₁, hu₂, h1, h2⟩
    · obtain ⟨hB', hwi, hw₁, _⟩ :=
        realises_update2_of_freshIn u₁ u₂ hR hne₁ hne₂ hne12 hfresh1 hfresh2
      exact .inl ⟨_, realises_append_iff.mpr ⟨hB', by simp [hwi, hw₁, hu₁, hu₂, h1, h2]⟩⟩
    · obtain ⟨hB', hwi, hw₁, _⟩ :=
        realises_update2_of_freshIn u₁ u₂ hR hne₁ hne₂ hne12 hfresh1 hfresh2
      exact .inr ⟨_, realises_append_iff.mpr ⟨hB', by simp [hwi, hw₁, hu₁, hu₂, h1, h2]⟩⟩

/-- No closed finite branch can be realised in any model. -/
theorem not_realises_of_branchClosed {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W}
    {I : ℕ → W} {B : List (BranchEntry α)} (hc : BranchClosed B) :
    ¬ Realises R vPlus vMinus I B := by
  intro hR
  obtain ⟨w, φ, v, h1, h2⟩ := branchClosed_iff.mp hc
  rw [realises_iff] at hR
  exact (BranchEntry.satOn_form_conj_iff.mp (hR _ h2)) (hR _ h1)

/-- No branch admitting a closed proof tree in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$
can be realised in any model. -/
theorem cutTree_not_isClosed_of_realises {B : List (BranchEntry α)} (t : CutTree α B)
    (ht : t.IsClosed) {W : Type w} {R : SetRel W W} {vPlus vMinus : α → Set W} {I : ℕ → W} :
    ¬ Realises R vPlus vMinus I B := by
  induction t generalizing I with
  | leaf => exact not_realises_of_branchClosed (CutTree.isClosed_leaf.mp ht)
  | step1 hr _ ih =>
    intro hR
    obtain ⟨I', hR'⟩ := linearRule_realises hR hr
    exact ih (CutTree.isClosed_step1.mp ht) hR'
  | step2 hr _ _ ihl ihr =>
    intro hR
    obtain ⟨htl, htr⟩ := CutTree.isClosed_step2.mp ht
    rcases branchRule_realises hR hr with ⟨I', hR'⟩ | ⟨I', hR'⟩
    · exact ihl htl hR'
    · exact ihr htr hR'

/-- Any provable finite branch is unrealisable across all nonempty models in `Type w`. -/
theorem provable_not_realisable {B : List (BranchEntry α)} (h : Provable B) :
    ¬ ∃ (W : Type w) (_ : Nonempty W) (R : SetRel W W) (vPlus vMinus : α → Set W) (I : ℕ → W),
      Realises R vPlus vMinus I B := by
  rintro ⟨W, _, R, vPlus, vMinus, I, hR⟩
  obtain ⟨t, ht⟩ := provable_iff.mp h
  exact cutTree_not_isClosed_of_realises t ht hR

/-- Soundness of $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$: every provable sequent
$\varphi \vdash \chi$ is valid on all nonempty frames in `Type w`. -/
theorem afde_soundness {φ χ : TriFormula α} (h : ProvableSequent φ χ) :
    TriFormula.ValidSequent.{u, w} φ χ := by
  rw [TriFormula.validSequent_iff]
  intro W inst R vPlus vMinus w hφ
  by_contra hχ
  apply provable_not_realisable.{u, w} (provableSequent_iff.mp h)
  refine ⟨W, inst, R, vPlus, vMinus, fun _ ↦ w, ?_⟩
  simp only [realises_iff, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, BranchEntry.satOn_form_t, BranchEntry.satOn_form_tBar]
  exact ⟨hφ, hχ⟩

end Soundness

section SubformulaProperty
universe u
variable {α : Type u}

private lemma subformula_neg_left {φ : TriFormula α} : φ.Subformula (.neg φ) :=
  TriFormula.subformula_neg_iff.mpr (.inr (TriFormula.Subformula.refl φ))

private lemma subformula_and_left {φ₁ φ₂ : TriFormula α} : φ₁.Subformula (.and φ₁ φ₂) :=
  TriFormula.subformula_and_iff.mpr (.inr (.inl (TriFormula.Subformula.refl φ₁)))

private lemma subformula_and_right {φ₁ φ₂ : TriFormula α} : φ₂.Subformula (.and φ₁ φ₂) :=
  TriFormula.subformula_and_iff.mpr (.inr (.inr (TriFormula.Subformula.refl φ₂)))

private lemma subformula_or_left {φ₁ φ₂ : TriFormula α} : φ₁.Subformula (.or φ₁ φ₂) :=
  TriFormula.subformula_or_iff.mpr (.inr (.inl (TriFormula.Subformula.refl φ₁)))

private lemma subformula_or_right {φ₁ φ₂ : TriFormula α} : φ₂.Subformula (.or φ₁ φ₂) :=
  TriFormula.subformula_or_iff.mpr (.inr (.inr (TriFormula.Subformula.refl φ₂)))

private lemma subformula_tri_left {φ : TriFormula α} : φ.Subformula (.tri φ) :=
  TriFormula.subformula_tri_iff.mpr (.inr (TriFormula.Subformula.refl φ))

/-- Every linear inference rule preserves any downward subformula-closed predicate holding on all
labelled formulas of the branch. -/
theorem linearRule_subformula {P : TriFormula α → Prop}
    (hP : ∀ {θ ψ : TriFormula α}, P ψ → θ.Subformula ψ → P θ)
    {B Δ : List (BranchEntry α)} (hB : ∀ w ψ v, .form w ψ v ∈ B → P ψ)
    (hr : LinearRule B Δ) : ∀ w ψ v, .form w ψ v ∈ B ++ Δ → P ψ := by
  intro w ψ v hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hB w ψ v h
  · cases hr with
    | negT h₀ | negF h₀ | negTBar h₀ | negFBar h₀ =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hP (hB _ _ _ h₀) subformula_neg_left
    | andT h₀ | andFBar h₀ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact hP (hB _ _ _ h₀) subformula_and_left
      · exact hP (hB _ _ _ h₀) subformula_and_right
    | andFLeft h₀ _ | andTBarLeft h₀ _ =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hP (hB _ _ _ h₀) subformula_and_right
    | andFRight h₀ _ | andTBarRight h₀ _ =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hP (hB _ _ _ h₀) subformula_and_left
    | orTLeft h₀ _ | orFBarLeft h₀ _ =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hP (hB _ _ _ h₀) subformula_or_right
    | orTRight h₀ _ | orFBarRight h₀ _ =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hP (hB _ _ _ h₀) subformula_or_left
    | orF h₀ | orTBar h₀ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact hP (hB _ _ _ h₀) subformula_or_left
      · exact hP (hB _ _ _ h₀) subformula_or_right
    | triT _ _ _ hv =>
      simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hB _ _ _ hv
    | triT' _ _ _ _ hv _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact hB _ _ _ hv
    | triB h₀ _ _ | triN h₀ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact hP (hB _ _ _ h₀) subformula_tri_left
    | triBPlus h₀ _ _ | triNPlus h₀ _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact hP (hB _ _ _ h₀) subformula_tri_left

/-- Every branching rule preserves any downward subformula-closed predicate holding on all
labelled formulas of the branch. -/
theorem branchRule_subformula {P : TriFormula α → Prop}
    (hP : ∀ {θ ψ : TriFormula α}, P ψ → θ.Subformula ψ → P θ)
    {B Δ₁ Δ₂ : List (BranchEntry α)} (hB : ∀ w ψ v, .form w ψ v ∈ B → P ψ)
    (hr : BranchRule B Δ₁ Δ₂) :
    (∀ w ψ v, .form w ψ v ∈ B ++ Δ₁ → P ψ) ∧ (∀ w ψ v, .form w ψ v ∈ B ++ Δ₂ → P ψ) := by
  cases hr with
  | analyticCut hsub _ =>
    obtain ⟨w', ψ', v', hmem', hθ⟩ := hsub
    have hφ : P _ := hP (hB w' ψ' v' hmem') hθ
    constructor <;> intro w ψ v hmem <;> rcases List.mem_append.mp hmem with h | h
    · exact hB w ψ v h
    · simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hφ
    · exact hB w ψ v h
    · simp only [List.mem_singleton, BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩; exact hφ
  | triF h₀ _ _ _ _ =>
    have hφ : P _ := hP (hB _ _ _ h₀) subformula_tri_left
    constructor <;> intro w ψ v hmem <;> rcases List.mem_append.mp hmem with h | h
    · exact hB w ψ v h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact hφ
    · exact hB w ψ v h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
        BranchEntry.form.injEq] at h
      rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact hφ

/-- Any downward subformula-closed predicate holding on all labelled formulas of the root branch
holds on every labelled formula appearing anywhere in a `CutTree`. -/
theorem cutTree_entryAppears_subformula {P : TriFormula α → Prop}
    (hP : ∀ {θ ψ : TriFormula α}, P ψ → θ.Subformula ψ → P θ)
    {B₀ : List (BranchEntry α)} (hB₀ : ∀ w ψ v, .form w ψ v ∈ B₀ → P ψ)
    (t : CutTree α B₀) {w : ℕ} {ψ : TriFormula α} {v : ValLabel}
    (he : t.EntryAppears (.form w ψ v)) : P ψ := by
  induction t with
  | leaf => exact hB₀ w ψ v (CutTree.entryAppears_leaf.mp he)
  | step1 hr _ ih =>
    rcases CutTree.entryAppears_step1.mp he with h | h
    · exact hB₀ w ψ v h
    · exact ih (linearRule_subformula hP hB₀ hr) h
  | step2 hr _ _ ihl ihr =>
    have hbr := branchRule_subformula hP hB₀ hr
    rcases CutTree.entryAppears_step2.mp he with h | h | h
    · exact hB₀ w ψ v h
    · exact ihl hbr.1 h
    · exact ihr hbr.2 h

/-- Every labelled formula appearing in a `CutTree` rooted at $\{w_0 : \varphi; \mathfrak{t},
w_0 : \chi; \overline{\mathfrak{t}}\}$ is a subformula of $\varphi$ or $\chi$. -/
theorem afde_subformula_property {w₀ : ℕ} {φ χ : TriFormula α}
    (t : CutTree α [.form w₀ φ .t, .form w₀ χ .tBar])
    {w : ℕ} {ψ : TriFormula α} {v : ValLabel}
    (he : t.EntryAppears (.form w ψ v)) : ψ.Subformula φ ∨ ψ.Subformula χ := by
  refine cutTree_entryAppears_subformula (P := fun θ ↦ θ.Subformula φ ∨ θ.Subformula χ)
    (fun h hsub ↦ h.imp (TriFormula.Subformula.trans hsub) (TriFormula.Subformula.trans hsub))
    (fun w' ψ' v' hmem ↦ ?_) t he
  simp only [List.mem_cons, List.not_mem_nil, or_false, BranchEntry.form.injEq] at hmem
  rcases hmem with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact .inl (TriFormula.Subformula.refl _)
  · exact .inr (TriFormula.Subformula.refl _)

/-- Subformula property for $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$: every
provable sequent $\varphi \vdash \chi$ has a closed proof tree in which every appearing labelled
formula is a subformula of either $\varphi$ or $\chi$. -/
theorem afde_closed_subformula_property {φ χ : TriFormula α} (h : ProvableSequent φ χ) :
    ∃ t : CutTree α [.form 0 φ .t, .form 0 χ .tBar],
      t.IsClosed ∧
      ∀ w ψ v, t.EntryAppears (.form w ψ v) → ψ.Subformula φ ∨ ψ.Subformula χ := by
  obtain ⟨t, ht⟩ := provable_iff.mp (provableSequent_iff.mp h)
  exact ⟨t, ht, fun _ _ _ he ↦ afde_subformula_property t he⟩

end SubformulaProperty

section BranchRealisation
universe u
variable {α : Type u}

/-- Canonical world assignment mapping each occurring label `w` to `branchWorlds.mk w hw` and
non-occurring labels to an arbitrary world of `branchWorlds B`. -/
noncomputable def CompleteOpenBranch.branchAssignment {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) (w : ℕ) : branchWorlds B := by
  classical
  exact if hw : OccursInSet B w then branchWorlds.mk w hw
    else Classical.choice hB.nonempty_branchWorlds

lemma CompleteOpenBranch.branchAssignment_def {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) (w : ℕ) : hB.branchAssignment w =
      @dite (branchWorlds B) (OccursInSet B w) (Classical.propDecidable _)
        (fun hw ↦ branchWorlds.mk w hw) (fun _ ↦ Classical.choice hB.nonempty_branchWorlds) :=
  rfl

@[grind =] theorem CompleteOpenBranch.branchAssignment_of_occursInSet
    {B : Set (BranchEntry α)} (hB : CompleteOpenBranch B) {w : ℕ} (hw : OccursInSet B w) :
    hB.branchAssignment w = branchWorlds.mk w hw := by
  rw [branchAssignment_def]; split_ifs; rfl

private lemma CompleteOpenBranch.tri_no_conj_on_succ {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) {w : branchWorlds B} {ψ : TriFormula α}
    (ht : .form w.val (.tri ψ) .t ∈ B) (hfBar : .form w.val (.tri ψ) .fBar ∈ B)
    (ih : ∀ u : branchWorlds B,
      (.form u.val ψ .t ∈ B → ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u) ∧
      (.form u.val ψ .f ∈ B → ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u) ∧
      (.form u.val ψ .tBar ∈ B → ¬ ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u) ∧
      (.form u.val ψ .fBar ∈ B → ¬ ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u)) :
    (∀ u : branchWorlds B, (w, u) ∈ branchRel B →
      (ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u ∨
        ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u) ∧
      ¬ (ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u ∧
        ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u)) ∧
    (∀ u₁ u₂ : branchWorlds B, (w, u₁) ∈ branchRel B → (w, u₂) ∈ branchRel B →
      (ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u₁ →
        ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u₂) ∧
      (ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u₁ →
        ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u₂)) := by
  have hdisj : ∀ u : branchWorlds B, (w, u) ∈ branchRel B →
      (.form u.val ψ .t ∈ B ∧ .form u.val ψ .fBar ∈ B) ∨
      (.form u.val ψ .tBar ∈ B ∧ .form u.val ψ .f ∈ B) := by
    intro u hu
    rw [mem_branchRel_iff] at hu
    rcases hB.analyticCut .t u.prop ht subformula_tri_left with hut | hutBar
    · have hufBar := hB.triT ht hfBar hu hut
      rw [ValLabel.conj_t, ValLabel.inv_tBar] at hufBar
      exact .inl ⟨hut, hufBar⟩
    · rw [ValLabel.conj_t] at hutBar
      have huf := hB.triT ht hfBar hu hutBar
      rw [ValLabel.conj_tBar, ValLabel.inv_t] at huf
      exact .inr ⟨hutBar, huf⟩
  constructor
  · intro u hu
    rcases hdisj u hu with ⟨hut, hufBar⟩ | ⟨hutBar, huf⟩
    · exact ⟨.inl ((ih u).1 hut), fun h ↦ (ih u).2.2.2 hufBar h.2⟩
    · exact ⟨.inr ((ih u).2.1 huf), fun h ↦ (ih u).2.2.1 hutBar h.1⟩
  · intro u₁ u₂ hu₁ hu₂
    have hu₁' := mem_branchRel_iff.mp hu₁
    have hu₂' := mem_branchRel_iff.mp hu₂
    rcases hdisj u₁ hu₁ with ⟨hut₁, hufBar₁⟩ | ⟨hutBar₁, huf₁⟩
    · have hufBar₁' : .form u₁.val ψ ValLabel.t.conj.inv ∈ B := by
        simpa [ValLabel.conj_t, ValLabel.inv_tBar] using hufBar₁
      obtain ⟨hut₂, _⟩ := hB.triT' ht hfBar hu₁' hu₂' hut₁ hufBar₁'
      exact ⟨fun _ ↦ (ih u₂).1 hut₂, fun hf₁ ↦ absurd hf₁ ((ih u₁).2.2.2 hufBar₁)⟩
    · have huf₁' : .form u₁.val ψ ValLabel.tBar.conj.inv ∈ B := by
        simpa [ValLabel.conj_tBar, ValLabel.inv_t] using huf₁
      obtain ⟨_, huf₂⟩ := hB.triT' ht hfBar hu₁' hu₂' hutBar₁ huf₁'
      rw [ValLabel.conj_tBar, ValLabel.inv_t] at huf₂
      exact ⟨fun hs₁ ↦ absurd hs₁ ((ih u₁).2.2.1 hutBar₁), fun _ ↦ (ih u₂).2.1 huf₂⟩

/-- Every labelled formula on a complete open branch `B` is satisfied (or refuted for conjugate
labels) at its world in the canonical branch model `(branchWorlds B, branchRel B, branchValPlus B,
branchValMinus B)`. -/
theorem CompleteOpenBranch.sat_fals_of_mem_branchModel {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) (φ : TriFormula α) (w : branchWorlds B) :
    (.form w.val φ .t ∈ B →
      φ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) w) ∧
    (.form w.val φ .f ∈ B →
      φ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) w) ∧
    (.form w.val φ .tBar ∈ B →
      ¬ φ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) w) ∧
    (.form w.val φ .fBar ∈ B →
      ¬ φ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) w) := by
  induction φ generalizing w with
  | var a =>
    refine ⟨fun ht ↦ ?_, fun hf ↦ ?_, fun htBar hsat ↦ ?_, fun hfBar hfals ↦ ?_⟩
    · exact TriFormula.sat_var.mpr (mem_branchValPlus_iff.mpr ht)
    · exact TriFormula.fals_var.mpr (mem_branchValMinus_iff.mpr hf)
    · exact hB.not_closed (branchClosedSet_iff.mpr
        ⟨w.val, .var a, .t, mem_branchValPlus_iff.mp (TriFormula.sat_var.mp hsat), htBar⟩)
    · exact hB.not_closed (branchClosedSet_iff.mpr
        ⟨w.val, .var a, .f, mem_branchValMinus_iff.mp (TriFormula.fals_var.mp hfals), hfBar⟩)
  | neg ψ ih =>
    refine ⟨fun ht ↦ ?_, fun hf ↦ ?_, fun htBar ↦ ?_, fun hfBar ↦ ?_⟩
    · exact TriFormula.sat_neg.mpr ((ih w).2.1 (hB.negT ht))
    · exact TriFormula.fals_neg.mpr ((ih w).1 (hB.negF hf))
    · exact fun h ↦ (ih w).2.2.2 (hB.negTBar htBar) (TriFormula.sat_neg.mp h)
    · exact fun h ↦ (ih w).2.2.1 (hB.negFBar hfBar) (TriFormula.fals_neg.mp h)
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun ht ↦ ?_, fun hf ↦ ?_, fun htBar ↦ ?_, fun hfBar ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hB.andT ht
      exact TriFormula.sat_and.mpr ⟨(ih₁ w).1 h1, (ih₂ w).1 h2⟩
    · rcases hB.analyticCut .f w.prop hf subformula_and_left with h1 | h1Bar
      · exact TriFormula.fals_and.mpr (.inl ((ih₁ w).2.1 h1))
      · exact TriFormula.fals_and.mpr (.inr ((ih₂ w).2.1 (hB.andFLeft hf h1Bar)))
    · intro hsat; rw [TriFormula.sat_and] at hsat
      rcases hB.analyticCut .t w.prop htBar subformula_and_left with h1 | h1Bar
      · exact (ih₂ w).2.2.1 (hB.andTBarLeft htBar h1) hsat.2
      · exact (ih₁ w).2.2.1 h1Bar hsat.1
    · obtain ⟨h1Bar, h2Bar⟩ := hB.andFBar hfBar
      rw [TriFormula.fals_and, not_or]; exact ⟨(ih₁ w).2.2.2 h1Bar, (ih₂ w).2.2.2 h2Bar⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun ht ↦ ?_, fun hf ↦ ?_, fun htBar ↦ ?_, fun hfBar ↦ ?_⟩
    · rcases hB.analyticCut .t w.prop ht subformula_or_left with h1 | h1Bar
      · exact TriFormula.sat_or.mpr (.inl ((ih₁ w).1 h1))
      · exact TriFormula.sat_or.mpr (.inr ((ih₂ w).1 (hB.orTLeft ht h1Bar)))
    · obtain ⟨h1, h2⟩ := hB.orF hf
      exact TriFormula.fals_or.mpr ⟨(ih₁ w).2.1 h1, (ih₂ w).2.1 h2⟩
    · obtain ⟨h1Bar, h2Bar⟩ := hB.orTBar htBar
      rw [TriFormula.sat_or, not_or]; exact ⟨(ih₁ w).2.2.1 h1Bar, (ih₂ w).2.2.1 h2Bar⟩
    · intro hfals; rw [TriFormula.fals_or] at hfals
      rcases hB.analyticCut .f w.prop hfBar subformula_or_left with h1 | h1Bar
      · exact (ih₂ w).2.2.2 (hB.orFBarLeft hfBar h1) hfals.2
      · exact (ih₁ w).2.2.2 h1Bar hfals.1
  | tri ψ ih =>
    refine ⟨fun ht ↦ ?_, fun hf ↦ ?_, fun htBar ↦ ?_, fun hfBar ↦ ?_⟩
    · rcases hB.analyticCut .f w.prop ht (TriFormula.Subformula.refl _) with hf | hfBar
      · rw [TriFormula.sat_tri, t1_iff, t2_iff]
        have hsucc : ∀ u : branchWorlds B, (w, u) ∈ branchRel B →
            ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u ∧
            ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u := by
          intro u hu
          obtain ⟨hut, huf⟩ := hB.triB ht hf (mem_branchRel_iff.mp hu)
          exact ⟨(ih u).1 hut, (ih u).2.1 huf⟩
        exact ⟨fun _ u₂ _ hu₂ ↦ ⟨fun _ ↦ (hsucc u₂ hu₂).1, fun _ ↦ (hsucc u₂ hu₂).2⟩,
          fun u₁ hu₁ ↦ .inl (hsucc u₁ hu₁).1⟩
      · obtain ⟨h1, h2⟩ := hB.tri_no_conj_on_succ ht hfBar ih
        exact TriFormula.sat_tri.mpr ⟨t1_iff.mpr h2, t2_iff.mpr fun u hu ↦ (h1 u hu).1⟩
    · rcases hB.analyticCut .t w.prop hf (TriFormula.Subformula.refl _) with ht | htBar
      · obtain ⟨wₖ, hrel, hkt, hkf⟩ := hB.triBPlus ht hf
        let u := branchWorlds.mk wₖ (occursInSet_iff.mpr ⟨_, hrel, Or.inr rfl⟩)
        have hu : (w, u) ∈ branchRel B := mem_branchRel_iff.mpr hrel
        exact TriFormula.fals_tri.mpr
          (.inr (.inr (f3_iff.mpr ⟨u, u, hu, hu, (ih u).1 hkt, (ih u).2.1 hkf⟩)))
      · obtain ⟨w₁, w₂, _, hrel₁, hrel₂, hopt⟩ := hB.triF hf htBar
        let u₁ := branchWorlds.mk w₁ (occursInSet_iff.mpr ⟨_, hrel₁, Or.inr rfl⟩)
        let u₂ := branchWorlds.mk w₂ (occursInSet_iff.mpr ⟨_, hrel₂, Or.inr rfl⟩)
        have hu₁ : (w, u₁) ∈ branchRel B := mem_branchRel_iff.mpr hrel₁
        have hu₂ : (w, u₂) ∈ branchRel B := mem_branchRel_iff.mpr hrel₂
        rcases hopt with ⟨ht₁, htBar₂⟩ | ⟨hf₁, hfBar₂⟩
        · exact TriFormula.fals_tri.mpr
            (.inl (f1_iff.mpr ⟨u₁, u₂, hu₁, hu₂, (ih u₁).1 ht₁, (ih u₂).2.2.1 htBar₂⟩))
        · exact TriFormula.fals_tri.mpr
            (.inr (.inl (f2_iff.mpr ⟨u₁, u₂, hu₁, hu₂, (ih u₁).2.1 hf₁, (ih u₂).2.2.2 hfBar₂⟩)))
    · intro hsat; rw [TriFormula.sat_tri, t1_iff, t2_iff] at hsat
      rcases hB.analyticCut .f w.prop htBar (TriFormula.Subformula.refl _) with hf | hfBar
      · obtain ⟨w₁, w₂, _, hrel₁, hrel₂, hopt⟩ := hB.triF hf htBar
        let u₁ := branchWorlds.mk w₁ (occursInSet_iff.mpr ⟨_, hrel₁, Or.inr rfl⟩)
        let u₂ := branchWorlds.mk w₂ (occursInSet_iff.mpr ⟨_, hrel₂, Or.inr rfl⟩)
        have h12 := hsat.1 ((mem_branchRel_iff (u := w) (v := u₁)).mpr hrel₁)
          ((mem_branchRel_iff (u := w) (v := u₂)).mpr hrel₂)
        rcases hopt with ⟨ht₁, htBar₂⟩ | ⟨hf₁, hfBar₂⟩
        · exact (ih u₂).2.2.1 htBar₂ (h12.1 ((ih u₁).1 ht₁))
        · exact (ih u₂).2.2.2 hfBar₂ (h12.2 ((ih u₁).2.1 hf₁))
      · obtain ⟨wₖ, hrel, hktBar, hkfBar⟩ := hB.triNPlus htBar hfBar
        let u := branchWorlds.mk wₖ (occursInSet_iff.mpr ⟨_, hrel, Or.inr rfl⟩)
        rcases hsat.2 ((mem_branchRel_iff (u := w) (v := u)).mpr hrel) with hs | hf
        · exact (ih u).2.2.1 hktBar hs
        · exact (ih u).2.2.2 hkfBar hf
    · intro hfals
      rcases hB.analyticCut .t w.prop hfBar (TriFormula.Subformula.refl _) with ht | htBar
      · obtain ⟨h1, h2⟩ := hB.tri_no_conj_on_succ ht hfBar ih
        rcases TriFormula.fals_tri.mp hfals with hf1 | hf2 | hf3
        · obtain ⟨u₁, u₂, hu₁, hu₂, hs₁, hns₂⟩ := f1_iff.mp hf1
          exact hns₂ ((h2 u₁ u₂ hu₁ hu₂).1 hs₁)
        · obtain ⟨u₁, u₂, hu₁, hu₂, hfu₁, hnf₂⟩ := f2_iff.mp hf2
          exact hnf₂ ((h2 u₁ u₂ hu₁ hu₂).2 hfu₁)
        · obtain ⟨u₁, u₂, hu₁, hu₂, hs₁, hfu₂⟩ := f3_iff.mp hf3
          exact (h1 u₁ hu₁).2 ⟨hs₁, (h2 u₂ u₁ hu₂ hu₁).2 hfu₂⟩
      · have hnone : ∀ u : branchWorlds B, (w, u) ∈ branchRel B →
            ¬ ψ.Sat (branchRel B) (branchValPlus B) (branchValMinus B) u ∧
            ¬ ψ.Fals (branchRel B) (branchValPlus B) (branchValMinus B) u := by
          intro u hu
          obtain ⟨hutBar, hufBar⟩ := hB.triN htBar hfBar (mem_branchRel_iff.mp hu)
          exact ⟨(ih u).2.2.1 hutBar, (ih u).2.2.2 hufBar⟩
        rcases TriFormula.fals_tri.mp hfals with hf1 | hf2 | hf3
        · obtain ⟨u₁, _, hu₁, _, hs₁, _⟩ := f1_iff.mp hf1; exact (hnone u₁ hu₁).1 hs₁
        · obtain ⟨u₁, _, hu₁, _, hfu₁, _⟩ := f2_iff.mp hf2; exact (hnone u₁ hu₁).2 hfu₁
        · obtain ⟨u₁, _, hu₁, _, hs₁, _⟩ := f3_iff.mp hf3; exact (hnone u₁ hu₁).1 hs₁

/-- The canonical branch model `(branchWorlds B, branchRel B, branchValPlus B, branchValMinus B)`
with assignment `hB.branchAssignment` realises every entry of a complete open branch `B`. -/
theorem CompleteOpenBranch.realisesSet_branchModel {B : Set (BranchEntry α)}
    (hB : CompleteOpenBranch B) :
    RealisesSet (branchRel B) (branchValPlus B) (branchValMinus B) hB.branchAssignment B := by
  rw [realisesSet_iff]
  intro e he
  cases e with
  | form w φ v =>
    have hw : OccursInSet B w := occursInSet_iff.mpr ⟨_, he, rfl⟩
    have hmem : .form (branchWorlds.mk w hw).val φ v ∈ B := by
      simpa only [branchWorlds.val_mk] using he
    have hsat := hB.sat_fals_of_mem_branchModel φ (branchWorlds.mk w hw)
    cases v
    · rw [BranchEntry.satOn_form_t, hB.branchAssignment_of_occursInSet hw]; exact hsat.1 hmem
    · rw [BranchEntry.satOn_form_f, hB.branchAssignment_of_occursInSet hw]; exact hsat.2.1 hmem
    · rw [BranchEntry.satOn_form_tBar, hB.branchAssignment_of_occursInSet hw]
      exact hsat.2.2.1 hmem
    · rw [BranchEntry.satOn_form_fBar, hB.branchAssignment_of_occursInSet hw]
      exact hsat.2.2.2 hmem
  | rel w₁ w₂ =>
    have hw₁ : OccursInSet B w₁ := occursInSet_iff.mpr ⟨_, he, Or.inl rfl⟩
    have hw₂ : OccursInSet B w₂ := occursInSet_iff.mpr ⟨_, he, Or.inr rfl⟩
    rw [BranchEntry.satOn_rel, hB.branchAssignment_of_occursInSet hw₁,
      hB.branchAssignment_of_occursInSet hw₂, mem_branchRel_iff,
      branchWorlds.val_mk, branchWorlds.val_mk]
    exact he

end BranchRealisation

section WorldRenaming
universe u
variable {α : Type u}

/-- Renaming world labels inside a `BranchEntry` along `f : ℕ → ℕ`. -/
def BranchEntry.mapWorlds (f : ℕ → ℕ) : BranchEntry α → BranchEntry α
  | .form w φ v => .form (f w) φ v
  | .rel w₁ w₂ => .rel (f w₁) (f w₂)

lemma BranchEntry.mapWorlds_def (f : ℕ → ℕ) (e : BranchEntry α) :
    e.mapWorlds f = match e with
      | .form w φ v => .form (f w) φ v | .rel w₁ w₂ => .rel (f w₁) (f w₂) := by
  cases e <;> rfl

@[simp, grind =] theorem BranchEntry.mapWorlds_form (f : ℕ → ℕ) (w : ℕ) (φ : TriFormula α)
    (v : ValLabel) : (BranchEntry.form w φ v).mapWorlds f = .form (f w) φ v := rfl

@[simp, grind =] theorem BranchEntry.mapWorlds_rel (f : ℕ → ℕ) (w₁ w₂ : ℕ) :
    (BranchEntry.rel (α := α) w₁ w₂).mapWorlds f = .rel (f w₁) (f w₂) := rfl

@[simp, grind =] theorem BranchEntry.mapWorlds_mapWorlds (f g : ℕ → ℕ) (e : BranchEntry α) :
    (e.mapWorlds g).mapWorlds f = e.mapWorlds (f ∘ g) := by
  cases e <;> rfl

private lemma mem_map_worlds {f : ℕ → ℕ} {B : List (BranchEntry α)} {e : BranchEntry α}
    (h : e ∈ B) : e.mapWorlds f ∈ B.map (BranchEntry.mapWorlds f) :=
  List.mem_map.mpr ⟨e, h, rfl⟩

private lemma occursIn_mapWorlds {f : ℕ → ℕ} {B : List (BranchEntry α)} {w : ℕ}
    (h : OccursIn B w) : OccursIn (B.map (BranchEntry.mapWorlds f)) (f w) := by
  obtain ⟨e, he, hm⟩ := occursIn_iff.mp h
  refine occursIn_iff.mpr ⟨e.mapWorlds f, mem_map_worlds he, ?_⟩
  cases e with
  | form _ _ _ => rw [BranchEntry.mentions_form_iff] at hm; subst hm; simp
  | rel _ _ => rw [BranchEntry.mentions_rel_iff] at hm; rcases hm with rfl | rfl <;> simp

private lemma freshIn_mapWorlds {f : ℕ → ℕ} (hf : Function.Injective f)
    {B : List (BranchEntry α)} {w : ℕ} (h : FreshIn B w) :
    FreshIn (B.map (BranchEntry.mapWorlds f)) (f w) := by
  intro ho
  obtain ⟨e', he', hm'⟩ := occursIn_iff.mp ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  apply h
  refine occursIn_iff.mpr ⟨e, he, ?_⟩
  cases e with
  | form _ _ _ =>
    rw [BranchEntry.mapWorlds_form, BranchEntry.mentions_form_iff] at hm'
    exact BranchEntry.mentions_form_iff.mpr (hf hm')
  | rel _ _ =>
    rw [BranchEntry.mapWorlds_rel, BranchEntry.mentions_rel_iff] at hm'
    rcases hm' with h1 | h2
    · exact BranchEntry.mentions_rel_iff.mpr (.inl (hf h1))
    · exact BranchEntry.mentions_rel_iff.mpr (.inr (hf h2))

private lemma branchClosed_mapWorlds {f : ℕ → ℕ} {B : List (BranchEntry α)}
    (h : BranchClosed B) : BranchClosed (B.map (BranchEntry.mapWorlds f)) := by
  obtain ⟨w, φ, v, h1, h2⟩ := branchClosed_iff.mp h
  exact branchClosed_iff.mpr ⟨f w, φ, v, mem_map_worlds h1, mem_map_worlds h2⟩

/-- Every linear rule application commutes with injective world-label renaming. -/
theorem linearRule_mapWorlds {f : ℕ → ℕ} (hf : Function.Injective f)
    {B Δ : List (BranchEntry α)} (hr : LinearRule B Δ) :
    LinearRule (B.map (BranchEntry.mapWorlds f)) (Δ.map (BranchEntry.mapWorlds f)) := by
  cases hr with
  | negT h => exact .negT (mem_map_worlds h)
  | negF h => exact .negF (mem_map_worlds h)
  | negTBar h => exact .negTBar (mem_map_worlds h)
  | negFBar h => exact .negFBar (mem_map_worlds h)
  | andT h => exact .andT (mem_map_worlds h)
  | andFLeft h1 h2 => exact .andFLeft (mem_map_worlds h1) (mem_map_worlds h2)
  | andFRight h1 h2 => exact .andFRight (mem_map_worlds h1) (mem_map_worlds h2)
  | andTBarLeft h1 h2 => exact .andTBarLeft (mem_map_worlds h1) (mem_map_worlds h2)
  | andTBarRight h1 h2 => exact .andTBarRight (mem_map_worlds h1) (mem_map_worlds h2)
  | andFBar h => exact .andFBar (mem_map_worlds h)
  | orTLeft h1 h2 => exact .orTLeft (mem_map_worlds h1) (mem_map_worlds h2)
  | orTRight h1 h2 => exact .orTRight (mem_map_worlds h1) (mem_map_worlds h2)
  | orF h => exact .orF (mem_map_worlds h)
  | orTBar h => exact .orTBar (mem_map_worlds h)
  | orFBarLeft h1 h2 => exact .orFBarLeft (mem_map_worlds h1) (mem_map_worlds h2)
  | orFBarRight h1 h2 => exact .orFBarRight (mem_map_worlds h1) (mem_map_worlds h2)
  | triT h1 h2 h3 h4 =>
    exact .triT (mem_map_worlds h1) (mem_map_worlds h2)
      (mem_map_worlds h3) (mem_map_worlds h4)
  | triT' h1 h2 h3 h4 h5 h6 =>
    exact .triT' (mem_map_worlds h1) (mem_map_worlds h2)
      (mem_map_worlds h3) (mem_map_worlds h4) (mem_map_worlds h5) (mem_map_worlds h6)
  | triB h1 h2 h3 =>
    exact .triB (mem_map_worlds h1) (mem_map_worlds h2) (mem_map_worlds h3)
  | triBPlus h1 h2 h3 =>
    exact .triBPlus (mem_map_worlds h1) (mem_map_worlds h2) (freshIn_mapWorlds hf h3)
  | triN h1 h2 h3 =>
    exact .triN (mem_map_worlds h1) (mem_map_worlds h2) (mem_map_worlds h3)
  | triNPlus h1 h2 h3 =>
    exact .triNPlus (mem_map_worlds h1) (mem_map_worlds h2) (freshIn_mapWorlds hf h3)

/-- Every branching rule application commutes with injective world-label renaming. -/
theorem branchRule_mapWorlds {f : ℕ → ℕ} (hf : Function.Injective f)
    {B Δ₁ Δ₂ : List (BranchEntry α)} (hr : BranchRule B Δ₁ Δ₂) :
    BranchRule (B.map (BranchEntry.mapWorlds f))
      (Δ₁.map (BranchEntry.mapWorlds f)) (Δ₂.map (BranchEntry.mapWorlds f)) := by
  cases hr with
  | analyticCut hsub ho =>
    obtain ⟨w', ψ, v', hmem, hφ⟩ := hsub
    exact .analyticCut ⟨f w', ψ, v', mem_map_worlds hmem, hφ⟩ (occursIn_mapWorlds ho)
  | triF h1 h2 h3 h4 hne =>
    exact .triF (mem_map_worlds h1) (mem_map_worlds h2)
      (freshIn_mapWorlds hf h3) (freshIn_mapWorlds hf h4) (fun heq ↦ hne (hf heq))

/-- Renaming all world labels in a `CutTree` along an injective map `f : ℕ → ℕ`. -/
def CutTree.mapWorlds {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ {B : List (BranchEntry α)}, CutTree α B → CutTree α (B.map (BranchEntry.mapWorlds f))
  | _, .leaf => .leaf
  | _, .step1 hr sub => .step1 (linearRule_mapWorlds hf hr)
      ((List.map_append (f := BranchEntry.mapWorlds f)).symm ▸ CutTree.mapWorlds hf sub)
  | _, .step2 hr left right => .step2 (branchRule_mapWorlds hf hr)
      ((List.map_append (f := BranchEntry.mapWorlds f)).symm ▸ CutTree.mapWorlds hf left)
      ((List.map_append (f := BranchEntry.mapWorlds f)).symm ▸ CutTree.mapWorlds hf right)

@[simp, grind =] theorem CutTree.mapWorlds_leaf {f : ℕ → ℕ} (hf : Function.Injective f)
    {B : List (BranchEntry α)} :
    (CutTree.leaf (α := α) (B := B)).mapWorlds hf = .leaf := rfl

private lemma CutTree.isClosed_cast {B₁ B₂ : List (BranchEntry α)} (h : B₁ = B₂)
    (t : CutTree α B₁) : (h ▸ t).IsClosed ↔ t.IsClosed := by
  subst h; rfl

private theorem CutTree.isClosed_mapWorlds {f : ℕ → ℕ} (hf : Function.Injective f)
    {B : List (BranchEntry α)} (t : CutTree α B) (ht : t.IsClosed) :
    (t.mapWorlds hf).IsClosed := by
  induction t with
  | leaf => exact branchClosed_mapWorlds (CutTree.isClosed_leaf.mp ht)
  | step1 hr sub ih =>
    rw [CutTree.mapWorlds, CutTree.isClosed_step1, CutTree.isClosed_cast]
    exact ih (CutTree.isClosed_step1.mp ht)
  | step2 hr left right ihl ihr =>
    rw [CutTree.mapWorlds, CutTree.isClosed_step2, CutTree.isClosed_cast, CutTree.isClosed_cast]
    obtain ⟨hl, hr'⟩ := CutTree.isClosed_step2.mp ht
    exact ⟨ihl hl, ihr hr'⟩

/-- Provability of a sequent branch $\{w_0 : \varphi; \mathfrak{t}, w_0 : \chi;
\overline{\mathfrak{t}}\}$ is invariant under the choice of root world label `w₀`. -/
theorem provable_pair_iff_provableSequent (w₀ : ℕ) (φ χ : TriFormula α) :
    Provable [.form w₀ φ .t, .form w₀ χ .tBar] ↔ ProvableSequent φ χ := by
  let sw := Equiv.swap (0 : ℕ) w₀
  have hsw : Function.Injective sw := sw.injective
  rw [provableSequent_iff, provable_iff, provable_iff]
  constructor
  · rintro ⟨t, ht⟩
    have hmap : List.map (BranchEntry.mapWorlds sw) [.form w₀ φ .t, .form w₀ χ .tBar] =
        [.form 0 φ .t, .form 0 χ .tBar] := by
      simp [sw, Equiv.swap_apply_right]
    exact ⟨hmap ▸ t.mapWorlds hsw,
      (CutTree.isClosed_cast hmap _).mpr (CutTree.isClosed_mapWorlds hsw t ht)⟩
  · rintro ⟨t, ht⟩
    have hmap : List.map (BranchEntry.mapWorlds sw) [.form 0 φ .t, .form 0 χ .tBar] =
        [.form w₀ φ .t, .form w₀ χ .tBar] := by
      simp [sw, Equiv.swap_apply_left]
    exact ⟨hmap ▸ t.mapWorlds hsw,
      (CutTree.isClosed_cast hmap _).mpr (CutTree.isClosed_mapWorlds hsw t ht)⟩

end WorldRenaming

section Examples
universe u
variable {α : Type u}

private lemma branchClosed_of_pair {B : List (BranchEntry α)} (w : ℕ) (φ : TriFormula α)
    (v : ValLabel) (h1 : .form w φ v ∈ B) (h2 : .form w φ v.conj ∈ B) : BranchClosed B :=
  branchClosed_iff.mpr ⟨w, φ, v, h1, h2⟩

private def goodProofLeft (p : α) :
    CutTree α ([.form 0 (TriFormula.var p).tri .t, .form 0 (TriFormula.var p).neg.tri .tBar] ++
      [.form 0 (TriFormula.var p).neg.tri .fBar]) :=
  .step1 (.triNPlus (wᵢ := 0) (wₖ := 1) (φ := (TriFormula.var p).neg)
      (by simp) (by simp) (by simp)) <|
  .step1 (.negTBar (w := 1) (φ := .var p) (by simp)) <|
  .step1 (.negFBar (w := 1) (φ := .var p) (by simp)) <|
  .step2 (.analyticCut (w := 0) (φ := (TriFormula.var p).tri) (v := .f)
      ⟨0, (TriFormula.var p).tri, .t, by simp, TriFormula.Subformula.refl _⟩
      (occursIn_iff.mpr ⟨.form 0 (TriFormula.var p).tri .t, by simp, rfl⟩))
    (.step1 (.triB (wᵢ := 0) (wⱼ := 1) (φ := .var p) (by simp) (by simp) (by simp)) .leaf)
    (.step1 (.triT (wᵢ := 0) (wⱼ := 1) (φ := TriFormula.var p) (v := .tBar)
      (by simp) (by simp) (by simp) (by simp)) .leaf)

private def goodProofRightLeft (p : α) :
    CutTree α (([.form 0 (TriFormula.var p).tri .t, .form 0 (TriFormula.var p).neg.tri .tBar] ++
      [.form 0 (TriFormula.var p).neg.tri .f]) ++
      [.rel 0 1, .rel 0 2, .form 1 (TriFormula.var p).neg .t,
        .form 2 (TriFormula.var p).neg .tBar]) :=
  .step1 (.negT (w := 1) (φ := .var p) (by simp)) <|
  .step1 (.negTBar (w := 2) (φ := .var p) (by simp)) <|
  .step2 (.analyticCut (w := 0) (φ := (TriFormula.var p).tri) (v := .fBar)
      ⟨0, (TriFormula.var p).tri, .t, by simp, TriFormula.Subformula.refl _⟩
      (occursIn_iff.mpr ⟨.form 0 (TriFormula.var p).tri .t, by simp, rfl⟩))
    (.step1 (.triT (wᵢ := 0) (wⱼ := 1) (φ := TriFormula.var p) (v := .f)
        (by simp) (by simp) (by simp) (by simp)) <|
      .step1 (.triT' (wᵢ := 0) (w₁ := 1) (w₂ := 2) (φ := TriFormula.var p) (v := .f)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) .leaf)
    (.step1 (.triB (wᵢ := 0) (wⱼ := 2) (φ := .var p) (by simp) (by simp) (by simp)) .leaf)

private def goodProofRightRight (p : α) :
    CutTree α (([.form 0 (TriFormula.var p).tri .t, .form 0 (TriFormula.var p).neg.tri .tBar] ++
      [.form 0 (TriFormula.var p).neg.tri .f]) ++
      [.rel 0 1, .rel 0 2, .form 1 (TriFormula.var p).neg .f,
        .form 2 (TriFormula.var p).neg .fBar]) :=
  .step1 (.negF (w := 1) (φ := .var p) (by simp)) <|
  .step1 (.negFBar (w := 2) (φ := .var p) (by simp)) <|
  .step2 (.analyticCut (w := 0) (φ := (TriFormula.var p).tri) (v := .fBar)
      ⟨0, (TriFormula.var p).tri, .t, by simp, TriFormula.Subformula.refl _⟩
      (occursIn_iff.mpr ⟨.form 0 (TriFormula.var p).tri .t, by simp, rfl⟩))
    (.step1 (.triT (wᵢ := 0) (wⱼ := 1) (φ := TriFormula.var p) (v := .t)
        (by simp) (by simp) (by simp) (by simp)) <|
      .step1 (.triT' (wᵢ := 0) (w₁ := 1) (w₂ := 2) (φ := TriFormula.var p) (v := .t)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) .leaf)
    (.step1 (.triB (wᵢ := 0) (wⱼ := 2) (φ := .var p) (by simp) (by simp) (by simp)) .leaf)

private def goodProofTree (p : α) :
    CutTree α [.form 0 (TriFormula.var p).tri .t, .form 0 (TriFormula.var p).neg.tri .tBar] :=
  .step2 (.analyticCut (w := 0) (φ := (TriFormula.var p).neg.tri) (v := .fBar)
      ⟨0, (TriFormula.var p).neg.tri, .tBar, by simp, TriFormula.Subformula.refl _⟩
      (occursIn_iff.mpr ⟨.form 0 (TriFormula.var p).tri .t, by simp, rfl⟩))
    (goodProofLeft p)
    (.step2 (.triF (wᵢ := 0) (w₁ := 1) (w₂ := 2) (φ := (TriFormula.var p).neg)
        (by simp) (by simp) (by simp) (by simp) (by omega))
      (goodProofRightLeft p)
      (goodProofRightRight p))

private lemma goodProofTree_isClosed (p : α) : (goodProofTree p).IsClosed := by
  simp only [goodProofTree, goodProofLeft, goodProofRightLeft, goodProofRightRight,
    CutTree.isClosed_step1, CutTree.isClosed_step2, CutTree.isClosed_leaf]
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact branchClosed_of_pair 1 (.var p) .t (by simp) (by simp)
  · exact branchClosed_of_pair 1 (.var p) .f (by simp) (by simp)
  · exact branchClosed_of_pair 2 (.var p) .f (by simp) (by simp)
  · exact branchClosed_of_pair 2 (.var p) .f (by simp) (by simp)
  · exact branchClosed_of_pair 2 (.var p) .t (by simp) (by simp)
  · exact branchClosed_of_pair 2 (.var p) .t (by simp) (by simp)

/-- Worked example: $\blacktriangle p \vdash \blacktriangle \neg p$ is provable in
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
theorem example_goodProof (p : α) :
    ProvableSequent (TriFormula.var p).tri (TriFormula.var p).neg.tri :=
  ⟨goodProofTree p, goodProofTree_isClosed p⟩

/-- Accessibility relation of the three-world countermodel for $\blacktriangle(q \vee \neg q)$. -/
def badProofRel : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2)}

lemma badProofRel_def : badProofRel = ({(0, 1), (0, 2)} : SetRel (Fin 3) (Fin 3)) := rfl

@[simp, grind =] theorem mem_badProofRel_iff {x y : Fin 3} :
    (x, y) ∈ badProofRel ↔ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by
  simp only [badProofRel_def, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]

/-- Positive valuation of the three-world countermodel for $\blacktriangle(q \vee \neg q)$. -/
def badProofValPlus : α → Set (Fin 3) := fun _ ↦ {0, 1}

lemma badProofValPlus_def (a : α) : (badProofValPlus a : Set (Fin 3)) = {0, 1} := rfl

@[simp, grind =] theorem mem_badProofValPlus_iff {a : α} {x : Fin 3} :
    x ∈ badProofValPlus a ↔ x = 0 ∨ x = 1 := by
  simp only [badProofValPlus_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Negative valuation of the three-world countermodel for $\blacktriangle(q \vee \neg q)$. -/
def badProofValMinus : α → Set (Fin 3) := fun _ ↦ {0, 1}

lemma badProofValMinus_def (a : α) : (badProofValMinus a : Set (Fin 3)) = {0, 1} := rfl

@[simp, grind =] theorem mem_badProofValMinus_iff {a : α} {x : Fin 3} :
    x ∈ badProofValMinus a ↔ x = 0 ∨ x = 1 := by
  simp only [badProofValMinus_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Worked countermodel example: in the three-world model `(Fin 3, badProofRel, badProofValPlus,
badProofValMinus)` at world `0`, the formula $\blacktriangle(q \vee \neg q)$ is not true. -/
theorem example_badProof_countermodel (q : α) :
    ¬ ((TriFormula.var q).or (TriFormula.var q).neg).tri.Sat
      badProofRel badProofValPlus badProofValMinus 0 := by
  intro hsat
  have ht2 := t2_iff.mp (TriFormula.sat_tri.mp hsat).2
  have h2 := ht2 (mem_badProofRel_iff.mpr (.inr ⟨rfl, rfl⟩))
  simp [TriFormula.sat_or, TriFormula.fals_or, TriFormula.sat_neg, TriFormula.fals_neg] at h2

/-- The formula $\blacktriangle(q \vee \neg q)$ is not valid on the three-world frame
`(Fin 3, badProofRel)`. -/
theorem example_badProof_not_validFormulaOnFrame (q : α) :
    ¬ TriFormula.ValidFormulaOnFrame badProofRel
      ((TriFormula.var q).or (TriFormula.var q).neg).tri :=
  fun h ↦ example_badProof_countermodel q (h badProofValPlus badProofValMinus 0)

/-- The labelled branch $\{0 : \blacktriangle(q \vee \neg q); \overline{\mathfrak{t}}\}$ is
not provable in $\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
theorem example_badProof_not_provable (q : α) :
    ¬ Provable [.form 0 ((TriFormula.var q).or (TriFormula.var q).neg).tri .tBar] := by
  intro hprov
  apply provable_not_realisable.{u, 0} hprov
  refine ⟨Fin 3, inferInstance, badProofRel, badProofValPlus, badProofValMinus, fun _ ↦ 0, ?_⟩
  simp [example_badProof_countermodel q]

/-- For any propositional variables `p` and `q`, the sequent
$p \vdash \blacktriangle(q \vee \neg q)$ is not provable in
$\mathbb{S}(\mathbf{K}^\blacktriangle_\mathbf{FDE})$. -/
theorem example_badProof_not_provableSequent (p q : α) :
    ¬ ProvableSequent (.var p) ((TriFormula.var q).or (TriFormula.var q).neg).tri := by
  intro hprov
  have hval := afde_soundness.{u, 0} hprov (Fin 3) badProofRel badProofValPlus badProofValMinus 0
  exact example_badProof_countermodel q (hval (by simp))

end Examples

end ParaconsistentModal

end Papers.arxiv_2402_11249

end
