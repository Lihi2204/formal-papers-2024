module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_10194.WireCodeLogical

/-!
# Dressed Minimum Distance Lower Bound for Wire Codes (Lemma `lem:d`)

This module proves Lemma `lem:d` of Baspin–Williamson (`arXiv:2410.10194`): for any input
stabilizer code of maximum check weight at most $\omega$, any wire code satisfies
$d_{\mathrm{in}} \le \max(1, \omega - 1)\, d_{\mathrm{wire}}$, hence
$d_{\mathrm{in}} \le \omega\, d_{\mathrm{wire}}$ for $\omega \ge 1$ and
$d_{\mathrm{in}} \le (\omega - 1)\, d_{\mathrm{wire}}$ for $\omega \ge 2$.

## Main results

* `Papers.arxiv_2410_10194.WireCodeSpec.minDist_wireCode_bound_max`: sharp unified bound
  $d_{\mathrm{in}} \le \max(1, \omega - 1)\, d_{\mathrm{wire}}$.
* `Papers.arxiv_2410_10194.WireCodeSpec.minDist_wireCode_ge`: **Lemma `lem:d`**.
* `Papers.arxiv_2410_10194.WireCodeSpec.minDist_wireCode_ge_sub_one`: sharper $(\omega - 1)$
  form for $\omega \ge 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 3
(lines 954–1006: Lemma `lem:d`).
-/

public section

noncomputable section

open Finset Submodule InformationTheory.Coding
open scoped BigOperators

namespace Papers.arxiv_2410_10194

private lemma zmod2_add_self_d (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_cases_d (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

namespace WireCodeSpec

section Distance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : PresentedStabilizerCode ι κ}


private def blockParity (spec : WireCodeSpec C) (v : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) :
    ZMod 2 × ZMod 2 :=
  v (.data q) + ∑ p : NonTrivPauli,
    (∑ i : Fin (spec.copyLen q p), (v (.copy q p i)).2) • p.toSymp

omit [DecidableEq κ] in
private lemma blockParity_add (spec : WireCodeSpec C)
    (v₁ v₂ : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) :
    spec.blockParity (v₁ + v₂) q = spec.blockParity v₁ q + spec.blockParity v₂ q := by
  simp only [blockParity, Pi.add_apply, Prod.snd_add, Finset.sum_add_distrib, add_smul]
  abel

omit [DecidableEq κ] in
private lemma blockParity_smul (spec : WireCodeSpec C) (c : ZMod 2)
    (v : WireQubit spec → ZMod 2 × ZMod 2) (q : ι) :
    spec.blockParity (c • v) q = c • spec.blockParity v q := by
  rcases zmod2_cases_d c with rfl | rfl <;> simp [blockParity]

omit [DecidableEq κ] in
private lemma blockParity_sum {α : Type*} (spec : WireCodeSpec C) (s : Finset α)
    (f : α → WireQubit spec → ZMod 2 × ZMod 2) (q : ι) :
    spec.blockParity (∑ a ∈ s, f a) q = ∑ a ∈ s, spec.blockParity (f a) q := by
  classical
  induction s using Finset.induction with
  | empty => simp [blockParity]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, blockParity_add, ih, Finset.sum_insert hat]

private lemma blockParity_copyCheck (spec : WireCodeSpec C) (q' : ι) (p' : NonTrivPauli)
    (j : Fin (spec.copyLen q' p')) (q : ι) :
    spec.blockParity (spec.copyCheckOp q' p' j).symplecticVec q = 0 := by
  rw [blockParity]
  by_cases hq : q = q'
  · subst hq
    by_cases hj : j.val = 0
    · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
      simp only [↓reduceIte]
      have hsum : (∑ p : NonTrivPauli,
          (∑ i : Fin (spec.copyLen q p),
            ((spec.copyCheckOp q p' j).symplecticVec (.copy q p i)).2) • p.toSymp) = p'.toSymp := by
        rw [Finset.sum_eq_single p']
        · rw [Finset.sum_eq_single j]
          · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
          · intro i _ hne
            rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
            have : (WireQubit.copy q p' i : WireQubit spec) ≠ .copy q p' j :=
              fun h ↦ hne (eq_of_heq (WireQubit.copy.inj h).2.2)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro p _ hne
          have h0 : (∑ i : Fin (spec.copyLen q p),
              ((spec.copyCheckOp q p' j).symplecticVec (.copy q p i)).2) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
              have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j :=
                fun h ↦ hne (WireQubit.copy.inj h).2.1
              simp [this]
          rw [h0, zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum]
      ext <;> exact zmod2_add_self_d _
    · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
      simp only [reduceCtorEq, or_self, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hp : p = p'
      · subst hp
        let jPrev : Fin (spec.copyLen q p) := ⟨j.val - 1, by omega⟩
        have hne : jPrev ≠ j := fun h ↦ by
          have := congrArg Fin.val h; dsimp [jPrev] at this; omega
        have hsum : (∑ i : Fin (spec.copyLen q p),
            ((spec.copyCheckOp q p j).symplecticVec (.copy q p i)).2) = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({jPrev, j} : Finset _))]
          · rw [Finset.sum_pair hne, symplecticVec_copyCheckOp_pos _ _ _ _ hj,
              symplecticVec_copyCheckOp_pos _ _ _ _ hj]
            simp only [jPrev, true_or, or_true, ↓reduceIte]
            exact zmod2_add_self_d _
          · intro i _ hi
            rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
            have h1 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p jPrev :=
              fun h ↦ hi.1 (eq_of_heq (WireQubit.copy.inj h).2.2)
            have h2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p j :=
              fun h ↦ hi.2 (eq_of_heq (WireQubit.copy.inj h).2.2)
            simp [jPrev, h1, h2]
        rw [hsum, zero_smul]
      · have hsum : (∑ i : Fin (spec.copyLen q p),
            ((spec.copyCheckOp q p' j).symplecticVec (.copy q p i)).2) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
            have h1 : (WireQubit.copy q p i : WireQubit spec) ≠
                .copy q p' ⟨j.val - 1, by omega⟩ := fun h ↦ hp (WireQubit.copy.inj h).2.1
            have h2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q p' j :=
              fun h ↦ hp (WireQubit.copy.inj h).2.1
            simp [h1, h2]
        rw [hsum, zero_smul]
  · have hdata0 : (spec.copyCheckOp q' p' j).symplecticVec (.data q) = 0 := by
      by_cases hj : j.val = 0
      · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
        have : (WireQubit.data q : WireQubit spec) ≠ .data q' := fun h ↦ hq (WireQubit.data.inj h)
        simp [this]
      · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
    rw [hdata0, zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have h0 : (∑ i : Fin (spec.copyLen q p),
        ((spec.copyCheckOp q' p' j).symplecticVec (.copy q p i)).2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        by_cases hj : j.val = 0
        · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
          have : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j :=
            fun h ↦ hq (WireQubit.copy.inj h).1
          simp [this]
        · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]
          have h1 : (WireQubit.copy q p i : WireQubit spec) ≠
              .copy q' p' ⟨j.val - 1, by omega⟩ := fun h ↦ hq (WireQubit.copy.inj h).1
          have h2 : (WireQubit.copy q p i : WireQubit spec) ≠ .copy q' p' j :=
            fun h ↦ hq (WireQubit.copy.inj h).1
          simp [h1, h2]
    rw [h0, zero_smul]

private def etaVec (spec : WireCodeSpec C) (s : κ) : WireQubit spec → ZMod 2 × ZMod 2 :=
  fun r ↦ match r with
    | .copy q p i => if spec.isPortCopy s q p i then (0, 1) else 0
    | _ => 0

omit [DecidableEq κ] in
private lemma blockParity_etaVec (spec : WireCodeSpec C) (s : κ) (q : ι) :
    spec.blockParity (spec.etaVec s) q = (C.check s).symplecticVec q := by
  rw [blockParity]
  change 0 + (∑ p : NonTrivPauli,
    (∑ i : Fin (spec.copyLen q p),
      (if spec.isPortCopy s q p i then (0, 1) else (0 : ZMod 2 × ZMod 2)).2) •
      p.toSymp) = (C.check s).symplecticVec q
  rw [zero_add]
  by_cases hnone : C.pauliAt q s = none
  · rw [C.pauliAt_eq_none_iff_symplecticVec_eq_zero.mp hnone]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have h0 : (∑ i : Fin (spec.copyLen q p),
        (if spec.isPortCopy s q p i then (0, 1) else (0 : ZMod 2 × ZMod 2)).2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬ spec.isPortCopy s q p i := fun h ↦ by
          obtain ⟨hp, _⟩ := (spec.isPortCopy_iff ..).mp h; rw [hnone] at hp; cases hp
        simp [hnot]
    rw [h0, zero_smul]
  · let hex := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr hnone)
    let p₀ := hex.choose
    have hp₀ : C.pauliAt q s = some p₀ := hex.choose_spec
    rw [Finset.sum_eq_single p₀]
    · rw [Finset.sum_eq_single (spec.attachIdx s q p₀ hp₀)]
      · have hpc : spec.isPortCopy s q p₀ (spec.attachIdx s q p₀ hp₀) :=
          (spec.isPortCopy_iff ..).mpr ⟨hp₀, rfl⟩
        simp only [hpc, ↓reduceIte, one_smul]
        exact (C.pauliAt_eq_some_iff.mp hp₀).symm
      · intro i _ hne
        have hnot : ¬ spec.isPortCopy s q p₀ i := fun h ↦ by
          obtain ⟨_, hi⟩ := (spec.isPortCopy_iff ..).mp h; exact hne hi.symm
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro p _ hne
      have h0 : (∑ i : Fin (spec.copyLen q p),
          (if spec.isPortCopy s q p i then (0, 1) else (0 : ZMod 2 × ZMod 2)).2) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hnot : ¬ spec.isPortCopy s q p i := fun h ↦ by
            obtain ⟨hp, _⟩ := (spec.isPortCopy_iff ..).mp h
            exact hne (Option.some.inj (hp.symm.trans hp₀))
          simp [hnot]
      rw [h0, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Lemma `lem:d` (sharp unified form)**: for any input stabilizer code `C` of maximum check
weight at most `ω`, the dressed minimum distance of any wire code satisfies
$d_{\mathrm{in}} \le \max(1, \omega - 1) \, d_{\mathrm{wire}}$. -/
theorem minDist_wireCode_bound_max (spec : WireCodeSpec C) {ω : ℕ} (hω : C.HasMaxWeight ω) :
    C.toStabilizerCode.minDist ≤
      max 1 (ω - 1) * spec.toPresentedSubsystemCode.toSubsystemCode.minDist := by
  classical
  let W := spec.toPresentedSubsystemCode.toSubsystemCode
  rcases Nat.eq_zero_or_pos C.toStabilizerCode.numLogicalQubits with hk0 | hkpos
  · have hno : ¬ ∃ L, C.toStabilizerCode.IsNontrivialLogical L := by
      rw [C.toStabilizerCode.exists_isNontrivialLogical_iff]; omega
    have hemp : {w : ℕ | ∃ L, C.toStabilizerCode.IsNontrivialLogical L ∧ L.weight = w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨L, hL, _⟩; exact hno ⟨L, hL⟩
    rw [StabilizerCode.minDist_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _
  · have hkw : 0 < W.numLogicalQubits := by rwa [spec.numLogicalQubits_wireCode]
    obtain ⟨Ltilde, hLtilde, hwt_tilde⟩ := W.exists_isDressedLogical_weight_eq_minDist hkw
    rw [← hwt_tilde]
    obtain ⟨B, g, hB, hg, hsymp⟩ :=
      SubsystemCode.isDressedLogical_iff_exists_bare_mul_gauge.mp hLtilde
    have hB_struct := (spec.bare_logical_structure.1 B).mp hB
    let L₀ := spec.dataPartOp B
    have hL₀ : C.toStabilizerCode.IsNontrivialLogical L₀ := hB_struct.1
    rw [StabilizerCode.isNontrivialLogical_def] at hL₀
    have hg_span : g.symplecticVec ∈ Submodule.span (ZMod 2)
        (Set.range fun c : WireCheck spec ↦ (spec.wireCheckOp c).symplecticVec) := by
      rw [← spec.gaugeSymplectic_eq_span]
      exact SubsystemCode.mem_gaugeSymplectic_iff.mpr ⟨g, hg, rfl⟩
    obtain ⟨coeff, hcoeff⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp hg_span
    let vData : WireQubit spec → ZMod 2 × ZMod 2 := fun r ↦ match r with
      | .data q => L₀.symplecticVec q
      | _ => 0
    let vCopy : WireQubit spec → ZMod 2 × ZMod 2 :=
      ∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
        coeff (.copyCheck q p j) • (spec.copyCheckOp q p j).symplecticVec
    let T_s (s : κ) : Finset (Fin ((spec.tree s).numAnc + 1)) :=
      Finset.univ.filter fun v ↦ coeff (.ancCheck s v) = 1
    let vAncS (s : κ) : WireQubit spec → ZMod 2 × ZMod 2 :=
      ∑ v ∈ T_s s, (spec.ancCheckOp s v).symplecticVec
    let vAnc : WireQubit spec → ZMod 2 × ZMod 2 := ∑ s : κ, vAncS s
    let vClean : WireQubit spec → ZMod 2 × ZMod 2 := vData + vCopy + vAnc
    have hclean_sub : (Finset.univ.filter fun r : WireQubit spec ↦ vClean r ≠ 0) ⊆
        Ltilde.support := by
      intro r hr
      have hr_ne : vClean r ≠ 0 := (Finset.mem_filter.mp hr).2
      rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, hsymp, PauliOp.symplecticVec_mul,
        hB_struct.2, ← hcoeff]
      have hdecomp :
          (∑ c : WireCheck spec, coeff c • (spec.wireCheckOp c).symplecticVec) r =
            (∑ q : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q p),
              coeff (.singleCopy q p i) • (spec.wireCheckOp (.singleCopy q p i)).symplecticVec) r +
            (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
              coeff (.singleAnc s e) • (spec.wireCheckOp (.singleAnc s e)).symplecticVec) r +
            vCopy r + vAnc r := by
        rw [sum_wireCheck]
        have hanc_eq :
            (∑ s : κ, ∑ v : Fin ((spec.tree s).numAnc + 1),
              coeff (.ancCheck s v) • (spec.wireCheckOp (.ancCheck s v)).symplecticVec) = vAnc := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show vAncS s = ∑ v ∈ T_s s, (spec.ancCheckOp s v).symplecticVec from rfl,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rcases zmod2_cases_d (coeff (.ancCheck s v)) with hc0 | hc1
          · simp [hc0]
          · simp [hc1]
        have hcopy_eq :
            (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q p),
              coeff (.copyCheck q p j) • (spec.wireCheckOp (.copyCheck q p j)).symplecticVec) =
            vCopy := by
          simp [vCopy]
        rw [hanc_eq, hcopy_eq]
        simp only [Pi.add_apply]
      rw [Pi.add_apply, hdecomp]
      cases r with
      | data q =>
        have hsc0 : (∑ q' : ι, ∑ p : NonTrivPauli, ∑ i : Fin (spec.copyLen q' p),
            coeff (.singleCopy q' p i) •
              (spec.wireCheckOp (.singleCopy q' p i)).symplecticVec) (.data q) = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, wireCheckOp_singleCopy]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by
              rw [NonTrivPauli.symplecticVec_singleOp]; simp
        have hsa0 : (∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
            coeff (.singleAnc s e) •
              (spec.wireCheckOp (.singleAnc s e)).symplecticVec) (.data q) = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, wireCheckOp_singleAnc]
          exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [NonTrivPauli.symplecticVec_singleOp]; simp
        rw [hsc0, hsa0, add_zero, zero_add, bareLiftVec_data]
        simpa [vClean, vData, add_assoc] using hr_ne
      | copy q p i =>
        have hclean_x : (vClean (.copy q p i)).1 = 0 := by
          have h1 : (vData (.copy q p i)).1 = 0 := rfl
          have h2 : (vCopy (.copy q p i)).1 = 0 := by
            simp only [vCopy, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst]
            refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj : j.val = 0
            · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]
              simp only [reduceCtorEq, ↓reduceIte]; split_ifs <;> simp
            · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; split_ifs <;> simp
          have h3 : (vAnc (.copy q p i)).1 = 0 := by
            simp only [vAnc, vAncS, Finset.sum_apply, Prod.fst_sum]
            refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            rw [symplecticVec_ancCheckOp_copy]
          simp [vClean, h1, h2, h3]
        have hclean_z_ne : (vClean (.copy q p i)).2 ≠ 0 := fun hz ↦ hr_ne (Prod.ext hclean_x hz)
        intro heq0
        apply hclean_z_ne
        have hz0 := congrArg Prod.snd heq0
        have hbl : (spec.bareLiftVec L₀.symplecticVec (.copy q p i)).2 = 0 := by simp
        have hsc : ((∑ q' : ι, ∑ p' : NonTrivPauli, ∑ i' : Fin (spec.copyLen q' p'),
            coeff (.singleCopy q' p' i') •
              (spec.wireCheckOp (.singleCopy q' p' i')).symplecticVec) (.copy q p i)).2 = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd,
            wireCheckOp_singleCopy]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
        have hsa : ((∑ s : κ, ∑ e : Fin (spec.tree s).numAnc,
            coeff (.singleAnc s e) •
              (spec.wireCheckOp (.singleAnc s e)).symplecticVec) (.copy q p i)).2 = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd,
            wireCheckOp_singleAnc]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
        simp only [vClean, vData, Pi.add_apply, Prod.snd_add, Prod.snd_zero, zero_add] at hz0 ⊢
        rw [hbl, hsc, hsa] at hz0
        simpa [add_assoc] using hz0
      | anc s e =>
        have hclean_x : (vClean (.anc s e)).1 = 0 := by
          have h1 : (vData (.anc s e)).1 = 0 := rfl
          have h2 : (vCopy (.anc s e)).1 = 0 := by
            simp only [vCopy, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum, Prod.smul_fst]
            refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj : j.val = 0
            · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
            · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
          have h3 : (vAnc (.anc s e)).1 = 0 := by
            simp only [vAnc, vAncS, Finset.sum_apply, Prod.fst_sum]
            refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            rw [symplecticVec_ancCheckOp_anc]
          simp [vClean, h1, h2, h3]
        have hclean_z_ne : (vClean (.anc s e)).2 ≠ 0 := fun hz ↦ hr_ne (Prod.ext hclean_x hz)
        intro heq0
        apply hclean_z_ne
        have hz0 := congrArg Prod.snd heq0
        have hbl : (spec.bareLiftVec L₀.symplecticVec (.anc s e)).2 = 0 := by simp
        have hsc : ((∑ q' : ι, ∑ p' : NonTrivPauli, ∑ i' : Fin (spec.copyLen q' p'),
            coeff (.singleCopy q' p' i') •
              (spec.wireCheckOp (.singleCopy q' p' i')).symplecticVec) (.anc s e)).2 = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd,
            wireCheckOp_singleCopy]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
        have hsa : ((∑ s' : κ, ∑ e' : Fin (spec.tree s').numAnc,
            coeff (.singleAnc s' e') •
              (spec.wireCheckOp (.singleAnc s' e')).symplecticVec) (.anc s e)).2 = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, Prod.snd_sum, Prod.smul_snd,
            wireCheckOp_singleAnc]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [NonTrivPauli.symplecticVec_singleOp]; split_ifs <;> simp
        simp only [vClean, vData, Pi.add_apply, Prod.snd_add, Prod.snd_zero, zero_add] at hz0 ⊢
        rw [hbl, hsc, hsa] at hz0
        simpa [add_assoc] using hz0
    have hclean_wt_le :
        (Finset.univ.filter fun r : WireQubit spec ↦ vClean r ≠ 0).card ≤ Ltilde.weight := by
      rw [PauliOp.weight_def]; exact Finset.card_le_card hclean_sub
    let Q₁ : Finset κ := Finset.univ.filter fun s ↦
      ∀ (q : ι) (hq : q ∈ (C.check s).support), spec.portNode s q hq ∈ T_s s
    let Q₂ : Finset κ := Finset.univ.filter fun s ↦
      (∃ (q : ι) (hq : q ∈ (C.check s).support), spec.portNode s q hq ∈ T_s s) ∧
      (∃ (q : ι) (hq : q ∈ (C.check s).support), spec.portNode s q hq ∉ T_s s)
    let ancActive : Finset (WireQubit spec) :=
      Finset.univ.filter fun r : WireQubit spec ↦
        vClean r ≠ 0 ∧ match r with | .anc _ _ => True | _ => False
    let dcActive : Finset (WireQubit spec) :=
      Finset.univ.filter fun r : WireQubit spec ↦
        vClean r ≠ 0 ∧ match r with | .anc _ _ => False | _ => True
    have hsplit_clean :
        (Finset.univ.filter fun r : WireQubit spec ↦ vClean r ≠ 0).card =
          dcActive.card + ancActive.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; cases r <;> simp [dcActive, ancActive]
      · rw [Finset.disjoint_left]
        intro r hr1 hr2
        have h1 := (Finset.mem_filter.mp hr1).2.2
        have h2 := (Finset.mem_filter.mp hr2).2.2
        cases r <;> simp at h1 h2
    have hQ₂_le_anc : Q₂.card ≤ ancActive.card := by
      rcases Q₂.eq_empty_or_nonempty with hQ₂e | ⟨s₀, hs₀⟩
      · simp [hQ₂e]
      · have hex : ∀ s ∈ Q₂, ∃ e : Fin (spec.tree s).numAnc, WireQubit.anc s e ∈ ancActive := by
          intro s hs
          obtain ⟨⟨q₁, hq₁, hin⟩, ⟨q₂, hq₂, hout⟩⟩ := (Finset.mem_filter.mp hs).2
          have hne : (T_s s).Nonempty := ⟨spec.portNode s q₁ hq₁, hin⟩
          have hnu : T_s s ≠ Finset.univ := fun hu ↦ hout (hu ▸ Finset.mem_univ _)
          obtain ⟨e, he⟩ := (spec.tree s).exists_edgeInCut_of_nonempty_of_ne_univ hne hnu
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, trivial⟩⟩
          have hvd : vData (.anc s e) = 0 := rfl
          have hvc : vCopy (.anc s e) = 0 := by
            simp only [vCopy, Finset.sum_apply, Pi.smul_apply]
            refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
              Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hj : j.val = 0
            · rw [symplecticVec_copyCheckOp_zero _ _ _ _ hj]; simp
            · rw [symplecticVec_copyCheckOp_pos _ _ _ _ hj]; simp
          have hva : vAnc (.anc s e) = (0, 1) := by
            simp only [vAnc, Finset.sum_apply]
            rw [Finset.sum_eq_single s]
            · simp only [vAncS, Finset.sum_apply]
              have honly : ∀ v ∈ T_s s, v ≠ e.succ → v ≠ (spec.tree s).parent e.succ →
                  (spec.ancCheckOp s v).symplecticVec (.anc s e) = 0 := fun v _ h1 h2 ↦ by
                rw [symplecticVec_ancCheckOp_anc]
                simp [CheckTree.not_incident_of_ne h1 h2]
              by_cases h1 : e.succ ∈ T_s s
              · have h2 : (spec.tree s).parent e.succ ∉ T_s s := fun h2 ↦ he (by simp [h1, h2])
                rw [Finset.sum_eq_single e.succ]
                · rw [symplecticVec_ancCheckOp_anc]
                  simp [(spec.tree s).incident_succ e]
                · intro v hv hne1; exact honly v hv hne1 (fun h2' ↦ h2 (h2' ▸ hv))
                · intro h; exact (h h1).elim
              · have h2 : (spec.tree s).parent e.succ ∈ T_s s := by
                  by_contra h2; exact he (by simp [h1, h2])
                rw [Finset.sum_eq_single ((spec.tree s).parent e.succ)]
                · rw [symplecticVec_ancCheckOp_anc]
                  simp [(spec.tree s).incident_parent e]
                · intro v hv hne2; exact honly v hv (fun h1' ↦ h1 (h1' ▸ hv)) hne2
                · intro h; exact (h h2).elim
            · intro s' _ hne
              simp only [vAncS, Finset.sum_apply]
              refine Finset.sum_eq_zero fun v _ ↦ ?_
              rw [symplecticVec_ancCheckOp_anc]; simp [hne.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp [vClean, hvd, hvc, hva]
        choose f hf using hex
        refine Finset.card_le_card_of_injOn
          (fun s ↦ if hs : s ∈ Q₂ then WireQubit.anc s (f s hs) else WireQubit.anc s₀ (f s₀ hs₀))
          ?_ ?_
        · intro s hs
          rw [Finset.mem_coe] at hs ⊢
          simp only [hs, ↓reduceDIte]
          exact hf s hs
        · intro s₁ hs₁ s₂ hs₂ h
          rw [Finset.mem_coe] at hs₁ hs₂
          simp only [hs₁, hs₂, ↓reduceDIte] at h
          exact (WireQubit.anc.inj h).1
    let vTarget : WireQubit spec → ZMod 2 × ZMod 2 :=
      vData + vCopy + ∑ s ∈ Q₁, spec.etaVec s
    let diffDC : Finset (WireQubit spec) :=
      Finset.univ.filter fun r : WireQubit spec ↦
        vTarget r ≠ 0 ∧ match r with | .anc _ _ => False | _ => True
    let q2CopySupp (s : κ) : Finset (WireQubit spec) :=
      Finset.univ.filter fun r : WireQubit spec ↦
        vAncS s r ≠ 0 ∧ match r with | .copy _ _ _ => True | _ => False
    have hq2_card : ∀ s ∈ Q₂, (q2CopySupp s).card ≤ ω - 1 := by
      intro s hs
      obtain ⟨_, ⟨qOut, hqOut_sup, hqOut_not⟩⟩ := (Finset.mem_filter.mp hs).2
      have hsub_inj :
          ∀ r ∈ q2CopySupp s, ∃ q : ι, q ∈ (C.check s).support.erase qOut ∧
            ∃ p i, r = .copy q p i ∧ spec.isPortCopy s q p i := by
        intro r hr
        obtain ⟨hr_ne, hr_copy⟩ := (Finset.mem_filter.mp hr).2
        cases r with
        | data _ => exact hr_copy.elim
        | anc _ _ => exact hr_copy.elim
        | copy q p i =>
          have hpc : spec.isPortCopy s q p i := by
            by_contra hnot
            apply hr_ne
            simp only [vAncS, Finset.sum_apply]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            rw [symplecticVec_ancCheckOp_copy]
            have : ¬ spec.isPortAt s v q p i := fun h ↦ by
              obtain ⟨hp, hi, _⟩ := (spec.isPortAt_iff ..).mp h
              exact hnot ((spec.isPortCopy_iff ..).mpr ⟨hp, hi⟩)
            simp [this]
          obtain ⟨hp, hi⟩ := (spec.isPortCopy_iff ..).mp hpc
          have hqsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
          have hqin : spec.portNode s q hqsup ∈ T_s s := by
            by_contra hout
            apply hr_ne
            simp only [vAncS, Finset.sum_apply]
            refine Finset.sum_eq_zero fun v hv ↦ ?_
            rw [symplecticVec_ancCheckOp_copy]
            have : ¬ spec.isPortAt s v q p i := fun h ↦ by
              obtain ⟨_, _, hveq⟩ := (spec.isPortAt_iff ..).mp h; exact hout (hveq ▸ hv)
            simp [this]
          have hqne : q ≠ qOut := fun h ↦ by subst h; exact hqOut_not hqin
          exact ⟨q, Finset.mem_erase.mpr ⟨hqne, hqsup⟩, p, i, rfl, hpc⟩
      let proj : WireQubit spec → ι := fun r ↦ match r with
        | .copy q _ _ => q
        | _ => qOut
      have hle_erase : (q2CopySupp s).card ≤ ((C.check s).support.erase qOut).card := by
        refine Finset.card_le_card_of_injOn proj ?_ ?_
        · intro r hr
          obtain ⟨q, hq, _, _, rfl, _⟩ := hsub_inj r (Finset.mem_coe.mp hr)
          exact Finset.mem_coe.mpr hq
        · intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨q₁, _, p₁, i₁, rfl, hpc₁⟩ := hsub_inj r₁ (Finset.mem_coe.mp hr₁)
          obtain ⟨q₂, _, p₂, i₂, rfl, hpc₂⟩ := hsub_inj r₂ (Finset.mem_coe.mp hr₂)
          obtain ⟨hp₁, hi₁⟩ := (spec.isPortCopy_iff ..).mp hpc₁
          obtain ⟨hp₂, hi₂⟩ := (spec.isPortCopy_iff ..).mp hpc₂
          have hq : q₁ = q₂ := heq
          subst hq
          have hp : p₁ = p₂ := Option.some.inj (hp₁.symm.trans hp₂)
          subst hp
          rw [← hi₁, ← hi₂]
      have herase : ((C.check s).support.erase qOut).card = (C.check s).weight - 1 := by
        rw [Finset.card_erase_of_mem hqOut_sup, PauliOp.weight_def]
      have hws := hω.weight_le s
      omega
    have hdiff_sub : diffDC ⊆ dcActive ∪ Q₂.biUnion q2CopySupp := by
      intro r hr
      obtain ⟨hr_ne, hr_dc⟩ := (Finset.mem_filter.mp hr).2
      by_cases hclean : vClean r ≠ 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclean, hr_dc⟩)
      · push Not at hclean
        have hne_anc : (∑ s ∈ Q₁, spec.etaVec s) r ≠ vAnc r := by
          intro heq
          apply hr_ne
          have : vTarget r = vClean r := by simp only [vTarget, vClean, Pi.add_apply]; rw [heq]
          rw [this, hclean]
        cases r with
        | anc _ _ => exact hr_dc.elim
        | data q =>
          exfalso; apply hne_anc
          have h1 : (∑ s ∈ Q₁, spec.etaVec s) (.data q) = 0 := by
            simp only [Finset.sum_apply]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
          have h2 : vAnc (.data q) = 0 := by
            simp only [vAnc, vAncS, Finset.sum_apply]
            exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦
              symplecticVec_ancCheckOp_data spec s v q
          rw [h1, h2]
        | copy q p i =>
          have hterm_eq : ∀ s : κ,
              vAncS s (.copy q p i) =
                if s ∈ Q₁ then spec.etaVec s (.copy q p i)
                else if s ∈ Q₂ then vAncS s (.copy q p i) else 0 := by
            intro s
            by_cases hs1 : s ∈ Q₁
            · simp only [hs1, ↓reduceIte]
              have hall := (Finset.mem_filter.mp hs1).2
              by_cases hpc : spec.isPortCopy s q p i
              · obtain ⟨hp, hi⟩ := (spec.isPortCopy_iff ..).mp hpc
                have hqsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
                let v₀ := spec.portNode s q hqsup
                have hv₀_in : v₀ ∈ T_s s := hall q hqsup
                simp only [vAncS, Finset.sum_apply, etaVec, hpc, ↓reduceIte]
                rw [Finset.sum_eq_single v₀]
                · rw [symplecticVec_ancCheckOp_copy]
                  have hpa : spec.isPortAt s v₀ q p i := (spec.isPortAt_iff ..).mpr ⟨hp, hi, rfl⟩
                  simp [hpa]
                · intro v _ hvne
                  rw [symplecticVec_ancCheckOp_copy]
                  have hnot : ¬ spec.isPortAt s v q p i := fun h ↦ by
                    obtain ⟨_, _, hveq⟩ := (spec.isPortAt_iff ..).mp h; exact hvne hveq.symm
                  simp [hnot]
                · intro h; exact (h hv₀_in).elim
              · simp only [vAncS, Finset.sum_apply, etaVec, hpc, ↓reduceIte]
                refine Finset.sum_eq_zero fun v _ ↦ ?_
                rw [symplecticVec_ancCheckOp_copy]
                have hnot : ¬ spec.isPortAt s v q p i := fun h ↦ by
                  obtain ⟨hp, hi, _⟩ := (spec.isPortAt_iff ..).mp h
                  exact hpc ((spec.isPortCopy_iff ..).mpr ⟨hp, hi⟩)
                simp [hnot]
            · simp only [hs1, ↓reduceIte]
              by_cases hs2 : s ∈ Q₂
              · simp [hs2]
              · simp only [hs2, ↓reduceIte]
                have hnone_in : ∀ (q' : ι) (hq' : q' ∈ (C.check s).support),
                    spec.portNode s q' hq' ∉ T_s s := by
                  have hnot1 : ¬ ∀ (q' : ι) (hq' : q' ∈ (C.check s).support),
                      spec.portNode s q' hq' ∈ T_s s := fun h ↦
                    hs1 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
                  push Not at hnot1
                  intro q' hq' hin
                  exact hs2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨q', hq', hin⟩, hnot1⟩)
                simp only [vAncS, Finset.sum_apply]
                refine Finset.sum_eq_zero fun v hv ↦ ?_
                rw [symplecticVec_ancCheckOp_copy]
                have hnot : ¬ spec.isPortAt s v q p i := fun h ↦ by
                  obtain ⟨hp, _, hveq⟩ := (spec.isPortAt_iff ..).mp h
                  exact hnone_in q (C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)) (hveq ▸ hv)
                simp [hnot]
          have hvAnc_split : vAnc (.copy q p i) =
              (∑ s ∈ Q₁, spec.etaVec s (.copy q p i)) + ∑ s ∈ Q₂, vAncS s (.copy q p i) := by
            simp only [vAnc, Finset.sum_apply]
            have hdisj : Disjoint Q₁ Q₂ := by
              rw [Finset.disjoint_left]
              intro s h1 h2
              obtain ⟨_, ⟨q', hq', hout⟩⟩ := (Finset.mem_filter.mp h2).2
              exact hout ((Finset.mem_filter.mp h1).2 q' hq')
            calc ∑ s : κ, vAncS s (.copy q p i)
              _ = ∑ s : κ, (if s ∈ Q₁ then spec.etaVec s (.copy q p i)
                    else if s ∈ Q₂ then vAncS s (.copy q p i) else 0) :=
                  Finset.sum_congr rfl fun s _ ↦ hterm_eq s
              _ = (∑ s : κ, if s ∈ Q₁ then spec.etaVec s (.copy q p i) else 0) +
                  (∑ s : κ, if s ∈ Q₂ then vAncS s (.copy q p i) else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun s _ ↦ ?_
                  by_cases h1 : s ∈ Q₁
                  · have h2 : s ∉ Q₂ := Finset.disjoint_left.mp hdisj h1
                    simp [h1, h2]
                  · simp [h1]
              _ = (∑ s ∈ Q₁, spec.etaVec s (.copy q p i)) + ∑ s ∈ Q₂, vAncS s (.copy q p i) := by
                  simp
          have hq2_sum_ne : (∑ s ∈ Q₂, vAncS s (.copy q p i)) ≠ 0 := by
            intro h0
            apply hne_anc
            rw [hvAnc_split, h0, add_zero]
            simp [Finset.sum_apply]
          obtain ⟨s, hsQ₂, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq2_sum_ne
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨s, hsQ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsne, trivial⟩⟩)
    -- Construct `L₁` directly from `L₀.symplecticVec + ∑ s ∈ Q₁, (C.check s).symplecticVec`.
    let vQ₁ : ι → ZMod 2 × ZMod 2 := ∑ s ∈ Q₁, (C.check s).symplecticVec
    let L₁ : PauliOp ι :=
      ⟨0, fun q ↦ (L₀.symplecticVec q + vQ₁ q).1, fun q ↦ (L₀.symplecticVec q + vQ₁ q).2⟩
    have hL₁_symp : L₁.symplecticVec = L₀.symplecticVec + vQ₁ := by
      ext q <;> simp [L₁]
    have hvQ₁_mem : vQ₁ ∈ C.toStabilizerCode.symplecticSubspace := by
      rw [C.symplecticSubspace_eq_span]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span ⟨s, rfl⟩
    have hL₁_nontriv : C.toStabilizerCode.IsNontrivialLogical L₁ := by
      rw [StabilizerCode.isNontrivialLogical_def,
        StabilizerCode.mem_centralizer_iff_mem_orthogonal, hL₁_symp]
      refine ⟨Submodule.add_mem _
        (StabilizerCode.mem_centralizer_iff_mem_orthogonal.mp hL₀.1)
        (C.toStabilizerCode.symplecticSubspace_le_orthogonal hvQ₁_mem), ?_⟩
      intro hmem
      apply hL₀.2
      have hadd := C.toStabilizerCode.symplecticSubspace.add_mem hmem hvQ₁_mem
      have hcancel : (L₀.symplecticVec + vQ₁) + vQ₁ = L₀.symplecticVec := by
        funext q; change (L₀.symplecticVec q + vQ₁ q) + vQ₁ q = L₀.symplecticVec q
        rw [add_assoc]
        have h0 : vQ₁ q + vQ₁ q = 0 := by ext <;> exact zmod2_add_self_d _
        rw [h0, add_zero]
      exact hcancel ▸ hadd
    have hbp_target : ∀ q : ι, spec.blockParity vTarget q = L₁.symplecticVec q := by
      intro q
      simp only [vTarget, blockParity_add]
      have h1 : spec.blockParity vData q = L₀.symplecticVec q := by
        rw [blockParity]
        have h0 : (∑ p : NonTrivPauli,
            (∑ i : Fin (spec.copyLen q p), (vData (.copy q p i)).2) • p.toSymp) = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [vData]
        rw [h0, add_zero]
      have h2 : spec.blockParity vCopy q = 0 := by
        rw [show vCopy = ∑ q' : ι, ∑ p : NonTrivPauli, ∑ j : Fin (spec.copyLen q' p),
          coeff (.copyCheck q' p j) • (spec.copyCheckOp q' p j).symplecticVec from rfl]
        rw [blockParity_sum]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [blockParity_sum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [blockParity_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [blockParity_smul, blockParity_copyCheck, smul_zero]
      have h3 : spec.blockParity (∑ s ∈ Q₁, spec.etaVec s) q = vQ₁ q := by
        rw [blockParity_sum]
        simp only [vQ₁, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ ↦ spec.blockParity_etaVec s q
      rw [h1, h2, add_zero, h3, hL₁_symp, Pi.add_apply]
    have hL₁_le_diff : L₁.weight ≤ diffDC.card := by
      rw [PauliOp.weight_def]
      have hex_q : ∀ q ∈ L₁.support, ∃ r ∈ diffDC,
          match r with | .data q' => q' = q | .copy q' _ _ => q' = q | .anc _ _ => False := by
        intro q hq
        have hbp_ne : spec.blockParity vTarget q ≠ 0 := by
          rw [hbp_target]
          exact PauliOp.mem_support_iff_symplecticVec_ne_zero.mp hq
        by_cases hd : vTarget (.data q) ≠ 0
        · exact ⟨.data q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, trivial⟩, rfl⟩
        · push Not at hd
          rw [blockParity, hd, zero_add] at hbp_ne
          obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbp_ne
          have hsum_ne : (∑ i : Fin (spec.copyLen q p), (vTarget (.copy q p i)).2) ≠ 0 :=
            fun h0 ↦ hp_ne (by rw [h0, zero_smul])
          obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          have hv_ne : vTarget (.copy q p i) ≠ 0 := fun h0 ↦ hi_ne (by rw [h0]; rfl)
          exact ⟨.copy q p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ne, trivial⟩, rfl⟩
      choose g hg using hex_q
      refine Finset.card_le_card_of_injOn
        (fun q ↦ if hq : q ∈ L₁.support then g q hq else WireQubit.data q) ?_ ?_
      · intro q hq
        rw [Finset.mem_coe] at hq ⊢
        simp only [hq, ↓reduceDIte]
        exact (hg q hq).1
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_coe] at hq₁ hq₂
        simp only [hq₁, hq₂, ↓reduceDIte] at heq
        have h1 := (hg q₁ hq₁).2
        have h2 := (hg q₂ hq₂).2
        rw [heq] at h1
        cases hq : g q₂ hq₂ with
        | data q' => rw [hq] at h1 h2; exact h1.symm.trans h2
        | copy q' _ _ => rw [hq] at h1 h2; exact h1.symm.trans h2
        | anc _ _ => rw [hq] at h1; exact h1.elim
    have hdiff_le : diffDC.card ≤ dcActive.card + (ω - 1) * Q₂.card := by
      calc diffDC.card
        _ ≤ (dcActive ∪ Q₂.biUnion q2CopySupp).card := Finset.card_le_card hdiff_sub
        _ ≤ dcActive.card + (Q₂.biUnion q2CopySupp).card := Finset.card_union_le _ _
        _ ≤ dcActive.card + ∑ s ∈ Q₂, (q2CopySupp s).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ dcActive.card + ∑ _s ∈ Q₂, (ω - 1) :=
            Nat.add_le_add_left (Finset.sum_le_sum hq2_card) _
        _ = dcActive.card + (ω - 1) * Q₂.card := by simp [mul_comm]
    have h1_le_m : 1 ≤ max 1 (ω - 1) := le_max_left _ _
    have hw_le_m : ω - 1 ≤ max 1 (ω - 1) := le_max_right _ _
    calc C.toStabilizerCode.minDist
      _ ≤ L₁.weight := C.toStabilizerCode.minDist_le_weight hL₁_nontriv
      _ ≤ diffDC.card := hL₁_le_diff
      _ ≤ dcActive.card + (ω - 1) * Q₂.card := hdiff_le
      _ ≤ max 1 (ω - 1) * dcActive.card + max 1 (ω - 1) * ancActive.card :=
          Nat.add_le_add
            (by simpa using Nat.mul_le_mul_right dcActive.card h1_le_m)
            (Nat.mul_le_mul hw_le_m hQ₂_le_anc)
      _ = max 1 (ω - 1) * (dcActive.card + ancActive.card) := by ring
      _ = max 1 (ω - 1) * (Finset.univ.filter fun r : WireQubit spec ↦ vClean r ≠ 0).card := by
          rw [hsplit_clean]
      _ ≤ max 1 (ω - 1) * Ltilde.weight := Nat.mul_le_mul_left _ hclean_wt_le

/-- **Lemma `lem:d`** (`main.tex`:954–957): for maximum input check weight `ω ≥ 1`,
$d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$. -/
theorem minDist_wireCode_ge (spec : WireCodeSpec C) {ω : ℕ} (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) :
    C.toStabilizerCode.minDist ≤
      ω * spec.toPresentedSubsystemCode.toSubsystemCode.minDist := by
  have hm : max 1 (ω - 1) ≤ ω := by omega
  exact (spec.minDist_wireCode_bound_max hω).trans (Nat.mul_le_mul_right _ hm)

/-- Sharper bound from the proof of Lemma `lem:d` (`main.tex`:1004): for `ω ≥ 2`,
$d_{\mathrm{in}} \le (\omega - 1) \, d_{\mathrm{wire}}$. -/
theorem minDist_wireCode_ge_sub_one (spec : WireCodeSpec C) {ω : ℕ} (hω : C.HasMaxWeight ω)
    (hω2 : 2 ≤ ω) :
    C.toStabilizerCode.minDist ≤
      (ω - 1) * spec.toPresentedSubsystemCode.toSubsystemCode.minDist := by
  have hm : max 1 (ω - 1) = ω - 1 := by omega
  simpa [hm] using spec.minDist_wireCode_bound_max hω

/-! ### Stabilizer check relations (`main.tex`:1009–1013) -/


end Distance

end WireCodeSpec

end Papers.arxiv_2410_10194
