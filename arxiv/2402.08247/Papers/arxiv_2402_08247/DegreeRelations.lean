module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ang Li, "Introenumerability,
   Autoreducibility, and Randomness", arXiv:2402.08247 (v1), https://arxiv.org/abs/2402.08247v1,
   DOI: https://doi.org/10.1017/jsl.2023.95. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08247.Defs

import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Enumeration and Hyper-Enumeration Degree Relations

Formalization of the degree hierarchy relations (Theorem 1.6) and hyper-cototality closure under
enumeration equivalence (Lemma 2.5) from Ang Li, *Introenumerability, Autoreducibility, and
Randomness* (`arXiv:2402.08247v1`), built on `Computability.HyperEnumerationReducible` and its
Sanchis calculus from `PaperLib.Computability.Enumeration.HyperEnumeration`:

- McCarthy's theorem (2018, Theorem 2.2) that every cototal enumeration degree is a uniformly
  introenumerable enumeration degree (`hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`),
  proved unconditionally under standard Lean axioms.
- The direct inclusion from uniformly introenumerable to introenumerable enumeration degrees
  (`hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`), proved unconditionally under
  standard Lean axioms.
- The conditional bridge to hyper-cototal enumeration degrees under
  `Computability.IntroenumerableToHyperCototalHypothesis`
  (`hasHyperCototalEDegree_of_hasIntroenumerableEDegree`) and their combination
  (`degree_hierarchy_relations`).
- Closure of hyper-cototal sets under enumeration equivalence
  (`isHyperCototal_of_hasHyperCototalEDegree`, Lemma 2.5), proved unconditionally under standard
  Lean axioms via Sanchis's embedding and complement theorems from
  `PaperLib.Computability.Enumeration.HyperEnumeration`.

## Main declarations

- `Papers.arxiv_2402_08247.hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`,
  `Papers.arxiv_2402_08247.hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`,
  `Papers.arxiv_2402_08247.hasHyperCototalEDegree_of_hasIntroenumerableEDegree`,
  `Papers.arxiv_2402_08247.degree_hierarchy_relations`: hierarchy of cototal, uniformly
  introenumerable, introenumerable, and hyper-cototal enumeration degrees.
- `Papers.arxiv_2402_08247.isHyperCototal_of_hasHyperCototalEDegree`: every set of hyper-cototal
  enumeration degree is hyper-cototal.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08247v1`):
- Section 1 (`\label{Thm_rel}`, lines 154–160):
  `hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree`,
  `hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree`,
  `hasHyperCototalEDegree_of_hasIntroenumerableEDegree`, `degree_hierarchy_relations`.
- Section 2 (Lemma 2.5, lines 199–205): `isHyperCototal_of_hasHyperCototalEDegree` (using
  `Computability.hyperEnumerationReducible_of_enumerationReducible`,
  `Computability.hyperEnumerationReducible_compl_of_enumerationReducible`, and
  `Computability.HyperEnumerationReducible.trans`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08247

open Computability Encodable Denumerable Nat.Partrec TauCeti.Enumeration
open PaperLib PaperLib.Computability PaperLib.Enumeration

/-! ### Degree hierarchy relations (Theorem 1.6) and Lemma 2.5 -/

section CototalToUniformlyIntroenumerable

private def negSet (σ : List Bool) : Set ℕ :=
  {j | ∃ h : j < σ.length, σ[j] = false}

private def goodWord (c : Code) (B : Set ℕ) (σ : List Bool) : Prop :=
  ∀ i (hi : i < σ.length),
    (σ[i] = true → i ∈ B) ∧
    (σ[i] = false → i ∉ enumOp (c.domStage σ.length : Set ℕ) (negSet σ))

private def negStageOk (c : Code) (σ : List Bool) : Prop :=
  ∀ i (hi : i < σ.length), σ[i] = false →
    i ∉ enumOp (c.domStage σ.length : Set ℕ) (negSet σ)

private def posCode (σ : List Bool) : ℕ :=
  Finset.equivBitIndices.symm (((List.range σ.length).filter fun i ↦ σ[i]? = some true).toFinset)

private def coversPos (τ σ : List Bool) : Prop :=
  ∃ h : τ.length ≤ σ.length,
    ∀ i (hi : i < τ.length), τ[i] = true → σ[i]'(lt_of_lt_of_le hi h) = true

private lemma goodWord_of_prefix {c : Code} {B : Set ℕ} {τ σ : List Bool}
    (hσ : goodWord c B σ) (hpref : τ <+: σ) : goodWord c B τ := by
  rcases hpref with ⟨r, rfl⟩
  intro i hi
  have hiσ : i < (τ ++ r).length := Nat.lt_of_lt_of_le hi (by simp)
  have hget : (τ ++ r)[i] = τ[i] := List.getElem_append_left hi
  refine ⟨fun ht ↦ (hσ i hiσ).1 (hget.trans ht), fun hf hmem ↦ (hσ i hiσ).2 (hget.trans hf) ?_⟩
  refine enumOp_mono ?_ ?_ hmem
  · exact Finset.coe_subset.mpr (c.monotone_domStage (by simp))
  · rintro j ⟨hj, hjf⟩
    exact ⟨Nat.lt_of_lt_of_le hj (by simp), (List.getElem_append_left hj).trans hjf⟩

private lemma goodWord_prefixWord_setToSeq {c : Code} {B : Set ℕ}
    (hB : enumOp {z | (c.eval z).Dom} Bᶜ = B) (n : ℕ) :
    goodWord c B (prefixWord (setToSeq B) n) := by
  intro i hi
  rw [getElem_prefixWord]
  refine ⟨fun ht ↦ (setToSeq_apply B i).mp ht, fun hf hmem ↦ ?_⟩
  have hiB : i ∉ B := (setToSeq_apply_eq_false B i).mp hf
  apply hiB
  rw [← hB]
  refine enumOp_mono ?_ ?_ hmem
  · intro z hz
    exact Set.mem_ofPred_eq.mpr
      (c.exists_mem_domStage_iff.mp ⟨(prefixWord (setToSeq B) n).length, Finset.mem_coe.mp hz⟩)
  · rintro j ⟨hj, hjf⟩
    rw [getElem_prefixWord] at hjf
    exact (setToSeq_apply_eq_false B j).mp hjf

private lemma primrecPred_imp {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

private lemma primrec_posCode : Primrec posCode := by
  have h_filter : Primrec fun σ : List Bool ↦
      (List.range σ.length).filter (fun i ↦ σ[i]? = some true) :=
    (Primrec.listFilterMap (Primrec.list_range.comp Primrec.list_length)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
          (Primrec.const (some true)))
        (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂).of_eq fun σ ↦ by
      rw [← List.filterMap_eq_filter]
      congr 1; funext i; by_cases h : σ[i]? = some true <;> simp [Option.guard, h]
  exact Primrec.equivBitIndices_symm_toFinset.comp h_filter

private lemma primrecPred_negStageOk (c : Code) : PrimrecPred (negStageOk c) := by
  have h_bit : PrimrecRel fun (j : ℕ) (p : List Bool × ℕ) ↦
      j < p.1.length ∧ p.1[j]? = some false :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).and
      (Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some false)))
  have h_all_bits : PrimrecPred fun p : List Bool × ℕ ↦
      ∀ j ∈ p.2.unpair.2.bitIndices, j < p.1.length ∧ p.1[j]? = some false :=
    (h_bit.forall_mem_list.comp
      (Primrec.nat_bitIndices.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      Primrec.id).of_eq fun _ ↦ Iff.rfl
  have h_stage : PrimrecRel fun (z : ℕ) (p : List Bool × ℕ) ↦
      z ∈ c.domStage p.1.length :=
    Code.primrecRel_mem_domStage.comp
      ((Primrec.const c).pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
      Primrec.fst
  have h_z_bad : PrimrecRel fun (z : ℕ) (p : List Bool × ℕ) ↦
      z ∈ c.domStage p.1.length → z.unpair.1 = p.2 →
        ¬ ∀ j ∈ z.unpair.2.bitIndices, j < p.1.length ∧ p.1[j]? = some false :=
    primrecPred_imp h_stage
      (primrecPred_imp
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (h_all_bits.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)).not)
  have h_i_bad : PrimrecRel fun (i : ℕ) (σ : List Bool) ↦
      σ[i]? = some false →
        ∀ z ∈ List.range σ.length,
          z ∈ c.domStage σ.length → z.unpair.1 = i →
            ¬ ∀ j ∈ z.unpair.2.bitIndices, j < σ.length ∧ σ[j]? = some false :=
    primrecPred_imp
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd Primrec.fst)
        (Primrec.const (some false)))
      (h_z_bad.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.snd.pair Primrec.fst))
  have h_main : PrimrecPred fun σ : List Bool ↦
      ∀ i ∈ List.range σ.length, σ[i]? = some false →
        ∀ z ∈ List.range σ.length,
          z ∈ c.domStage σ.length → z.unpair.1 = i →
            ¬ ∀ j ∈ z.unpair.2.bitIndices, j < σ.length ∧ σ[j]? = some false :=
    (h_i_bad.forall_mem_list.comp
      (Primrec.list_range.comp Primrec.list_length) Primrec.id).of_eq fun _ ↦ Iff.rfl
  refine h_main.of_eq fun σ ↦ ?_
  simp only [negStageOk, List.mem_range, mem_enumOp, not_exists, not_and]
  constructor
  · intro hall i hi hfalse
    have hi_some : σ[i]? = some false := by rw [List.getElem?_eq_getElem hi, hfalse]
    intro u hu_dom hsub
    have hu_lt : Nat.pair i u < σ.length := Finset.mem_range.mp (c.domStage_subset_range _ hu_dom)
    refine hall i hi hi_some (Nat.pair i u) hu_lt hu_dom (by simp) fun j hj_bits ↦ ?_
    have hj_mem : j ∈ Finset.equivBitIndices u := by simpa using hj_bits
    obtain ⟨hj_lt, hj_false⟩ := hsub hj_mem
    exact ⟨hj_lt, by rw [List.getElem?_eq_getElem hj_lt, hj_false]⟩
  · intro hall i hi hi_some z hz_lt hz_dom hz_fst hbits
    have hfalse : σ[i] = false := by
      rw [List.getElem?_eq_getElem hi] at hi_some
      exact Option.some.inj hi_some
    refine hall i hi hfalse z.unpair.2 (by rwa [← hz_fst, Nat.pair_unpair]) fun j hj_mem ↦ ?_
    obtain ⟨hj_lt, hj_some⟩ := hbits j (by simpa using hj_mem)
    rw [List.getElem?_eq_getElem hj_lt] at hj_some
    exact ⟨hj_lt, Option.some.inj hj_some⟩

private lemma primrecPred_coversPos :
    PrimrecPred fun p : List Bool × List Bool ↦ coversPos p.1 p.2 := by
  have h_bit : PrimrecRel fun (i : ℕ) (p : List Bool × List Bool) ↦
      p.1[i]? = some true → p.2[i]? = some true :=
    primrecPred_imp
      (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some true)))
      (Primrec.eq.comp (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const (some true)))
  have h_all : PrimrecPred fun p : List Bool × List Bool ↦
      p.1.length ≤ p.2.length ∧
        ∀ i ∈ List.range p.1.length, p.1[i]? = some true → p.2[i]? = some true :=
    (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)).and
      ((h_bit.forall_mem_list.comp
        (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id).of_eq
        fun _ ↦ Iff.rfl)
  refine h_all.of_eq fun p ↦ ?_
  simp only [coversPos, List.mem_range]
  refine ⟨fun ⟨hlen, hall⟩ ↦ ⟨hlen, fun i hi htrue ↦ ?_⟩,
    fun ⟨hlen, hall⟩ ↦ ⟨hlen, fun i hi hsome ↦ ?_⟩⟩
  · have hsome : p.1[i]? = some true := by rw [List.getElem?_eq_getElem hi, htrue]
    have hsome₂ := hall i hi hsome
    rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen)] at hsome₂
    exact Option.some.inj hsome₂
  · rw [List.getElem?_eq_getElem hi] at hsome
    rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen), hall i hi (Option.some.inj hsome)]

private lemma goodWord_iff_posCode_and_negStageOk {c : Code} {B : Set ℕ} {σ : List Bool} :
    goodWord c B σ ↔
      (Finset.equivBitIndices (posCode σ) : Set ℕ) ⊆ B ∧ negStageOk c σ := by
  simp only [goodWord, negStageOk, posCode, Finset.equivBitIndices.apply_symm_apply,
    Set.subset_def, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, fun i hi hf ↦ (h i hi).2 hf⟩
    rintro i ⟨hi, hi_some⟩
    rw [List.getElem?_eq_getElem hi] at hi_some
    exact (h i hi).1 (Option.some.inj hi_some)
  · rintro ⟨hpos, hneg⟩ i hi
    refine ⟨fun ht ↦ hpos i ⟨hi, ?_⟩, hneg i hi⟩
    rw [List.getElem?_eq_getElem hi, ht]

private lemma exists_infinite_path_of_infinite_encode {Y : Set ℕ} (hYinf : Y.Infinite)
    (hYT : ∀ t ∈ Y, ∃ σ : List Bool, t = encode σ) :
    ∃ X : ℕ → Bool, ∀ n : ℕ, ∃ σ : List Bool, encode σ ∈ Y ∧ prefixWord X n <+: σ := by
  classical
  let extSet (ρ : List Bool) : Set ℕ := {t ∈ Y | ∃ σ : List Bool, t = encode σ ∧ ρ <+: σ}
  have hext_nil : (extSet []).Infinite := by
    have heq : extSet [] = Y := by
      ext t
      exact ⟨fun ht ↦ ht.1, fun ht ↦ let ⟨σ, hσ⟩ := hYT t ht; ⟨ht, σ, hσ, List.nil_prefix⟩⟩
    rwa [heq]
  have hext_step : ∀ ρ : List Bool, (extSet ρ).Infinite →
      (extSet (ρ ++ [false])).Infinite ∨ (extSet (ρ ++ [true])).Infinite := by
    intro ρ hinf
    by_contra! hboth
    have hsub : extSet ρ ⊆ {encode ρ} ∪ extSet (ρ ++ [false]) ∪ extSet (ρ ++ [true]) := by
      rintro t ⟨htY, σ, rfl, hpref⟩
      rcases hpref with ⟨r, rfl⟩
      cases r with
      | nil => simp
      | cons b r' =>
        cases b
        · left; right
          exact ⟨htY, ρ ++ false :: r', rfl, ⟨r', by simp⟩⟩
        · right
          exact ⟨htY, ρ ++ true :: r', rfl, ⟨r', by simp⟩⟩
    exact hinf (((Set.finite_singleton (encode ρ)).union hboth.1).union hboth.2 |>.subset hsub)
  let step : List Bool → List Bool := fun ρ ↦
    if (extSet (ρ ++ [false])).Infinite then ρ ++ [false] else ρ ++ [true]
  let path : ℕ → List Bool := Nat.rec [] (fun _ ρ ↦ step ρ)
  have hpath_succ : ∀ n : ℕ, path (n + 1) = step (path n) := fun _ ↦ rfl
  have hpath_len : ∀ n : ℕ, (path n).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hpath_succ]
      dsimp only [step]
      split_ifs <;> simp [ih]
  have hpath_inf : ∀ n : ℕ, (extSet (path n)).Infinite := by
    intro n
    induction n with
    | zero => exact hext_nil
    | succ n ih =>
      rw [hpath_succ]
      dsimp only [step]
      split_ifs with h0
      · exact h0
      · exact (hext_step (path n) ih).resolve_left h0
  have hpath_pref : ∀ n : ℕ, path n <+: path (n + 1) := by
    intro n
    rw [hpath_succ]
    dsimp only [step]
    split_ifs <;> simp
  let X : ℕ → Bool :=
    fun n ↦ (path (n + 1))[n]'(by have h1 := hpath_len (n + 1); omega)
  have hpref_path : ∀ n : ℕ, prefixWord X n = path n := by
    intro n
    induction n with
    | zero => exact prefixWord_zero X
    | succ n ih =>
      rw [prefixWord_succ, ih]
      refine List.ext_getElem (by simp [hpath_len]) fun i hi₁ hi₂ ↦ ?_
      by_cases hilt : i < n
      · have hpi : i < (path n).length := by rwa [hpath_len]
        rw [List.getElem_append_left hpi, (hpath_pref n).getElem hpi]
      · have hieq : i = n := by
          have : i < n + 1 := by simpa [hpath_len] using hi₁
          omega
        subst hieq
        simp [X, hpath_len]
  refine ⟨X, fun n ↦ ?_⟩
  obtain ⟨t, htY, σ, rfl, hpref⟩ := (hpath_inf n).nonempty
  exact ⟨σ, htY, hpref_path n ▸ hpref⟩

end CototalToUniformlyIntroenumerable

/-- McCarthy's theorem (2018, Theorem 2.2): every cototal enumeration degree is a uniformly
introenumerable enumeration degree. -/
theorem hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree {A : Set ℕ}
    (hA : HasCototalEDegree A) : HasUniformlyIntroenumerableEDegree A := by
  rw [hasCototalEDegree_iff] at hA
  obtain ⟨B, hAB, hB_cot⟩ := hA
  obtain ⟨hAB₁, hAB₂⟩ := enumerationEquiv_iff.mp hAB
  by_cases hBfin : B.Finite
  · have hBre : REPred (· ∈ B) := REPred.finite hBfin
    have hAre : REPred (· ∈ A) := REPred.of_enumerationReducible hAB₁ hBre
    have hAuniv : EnumerationEquiv A Set.univ :=
      enumerationEquiv_iff.mpr
        ⟨(rePred_iff_forall_enumerationReducible.mp hAre) Set.univ,
         (rePred_iff_forall_enumerationReducible.mp REPred.univ) A⟩
    rw [hasUniformlyIntroenumerableEDegree_iff]
    exact ⟨Set.univ, hAuniv, isUniformlyIntroenumerable_univ⟩
  · have hBinf : B.Infinite := hBfin
    rw [isCototal_iff, enumerationReducible_def] at hB_cot
    obtain ⟨W, hW, hWB⟩ := hB_cot
    obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
    let c : Code := ofNat Code e
    have hB_eq : enumOp {z | (c.eval z).Dom} Bᶜ = B := by
      have hW_eq : ceSet e = {z | (c.eval z).Dom} := Set.ext fun z ↦ mem_ceSet
      rwa [← hW_eq]
    let T : Set ℕ := {t | ∃ σ : List Bool, t = encode σ ∧ goodWord c B σ}
    have hT_inf : T.Infinite := by
      let f : ℕ → ℕ := fun n ↦ encode (prefixWord (setToSeq B) n)
      have hinj : Function.Injective f := by
        intro m n hmn
        have hlen := congrArg List.length (encode_injective hmn)
        simpa using hlen
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨prefixWord (setToSeq B) n, rfl, goodWord_prefixWord_setToSeq hB_eq n⟩
    have hBT : EnumerationReducible B T := by
      let R_BT : ℕ → List Bool → Prop := fun z σ ↦
        z.unpair.2 = 2 ^ encode σ ∧ ∃ hi : z.unpair.1 < σ.length, σ[z.unpair.1] = true
      have hR_BT : PrimrecRel R_BT :=
        (Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.encode.comp Primrec.snd))).and
          ((Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.snd
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
            (Primrec.const (some true))).of_eq fun p ↦ by
            by_cases hlt : p.1.unpair.1 < p.2.length
            · rw [List.getElem?_eq_getElem hlt]; simp [hlt]
            · rw [List.getElem?_eq_none (not_lt.mp hlt)]; simp [hlt])
      let W_BT : Set ℕ := {z | ∃ σ : List Bool, R_BT z σ}
      have hW_BT : REPred (· ∈ W_BT) :=
        (REPred.exists_primcodable hR_BT.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      rw [enumerationReducible_def]
      refine ⟨W_BT, hW_BT, Set.ext fun i ↦ ?_⟩
      rw [mem_enumOp]
      constructor
      · rintro ⟨u, ⟨σ, hu_eq, hi_lt, htrue⟩, hsub⟩
        simp only [Nat.unpair_pair] at hu_eq hi_lt htrue
        subst hu_eq
        have hencT : encode σ ∈ T := by
          have : (Finset.equivBitIndices (2 ^ encode σ) : Set ℕ) = {encode σ} := by ext w; simp
          rw [this] at hsub
          exact hsub rfl
        obtain ⟨σ', henc_eq, hgood⟩ := hencT
        obtain rfl := encode_injective henc_eq
        have hi_lt' : i < σ.length := by simpa using hi_lt
        exact (hgood i hi_lt').1 htrue
      · intro hiB
        let σ := prefixWord (setToSeq B) (i + 1)
        have hi_lt : i < σ.length := by simp [σ]
        have htrue : σ[i] = true := by
          rw [getElem_prefixWord]; exact (setToSeq_apply B i).mpr hiB
        refine ⟨2 ^ encode σ, ⟨σ, by simp, by simpa using hi_lt, by simpa using htrue⟩, ?_⟩
        intro w hw
        have hw_eq : w = encode σ := by simpa using hw
        subst hw_eq
        exact ⟨σ, rfl, goodWord_prefixWord_setToSeq hB_eq (i + 1)⟩
    have hTB : EnumerationReducible T B := by
      let R_TB : ℕ → List Bool → Prop := fun z σ ↦
        z.unpair.1 = encode σ ∧ z.unpair.2 = posCode σ ∧ negStageOk c σ
      have hR_TB : PrimrecRel R_TB :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.encode.comp Primrec.snd)).and
          ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (primrec_posCode.comp Primrec.snd)).and
            ((primrecPred_negStageOk c).comp Primrec.snd))
      let W_TB : Set ℕ := {z | ∃ σ : List Bool, R_TB z σ}
      have hW_TB : REPred (· ∈ W_TB) :=
        (REPred.exists_primcodable hR_TB.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      rw [enumerationReducible_def]
      refine ⟨W_TB, hW_TB, Set.ext fun t ↦ ?_⟩
      rw [mem_enumOp]
      constructor
      · rintro ⟨u, ⟨σ, ht_eq, hu_eq, hneg⟩, hsub⟩
        simp only [Nat.unpair_pair] at ht_eq hu_eq
        subst ht_eq hu_eq
        exact ⟨σ, rfl, goodWord_iff_posCode_and_negStageOk.mpr ⟨hsub, hneg⟩⟩
      · rintro ⟨σ, rfl, hgood⟩
        obtain ⟨hpos, hneg⟩ := goodWord_iff_posCode_and_negStageOk.mp hgood
        exact ⟨posCode σ, ⟨σ, by simp, by simp, hneg⟩, hpos⟩
    have hT_uie : IsUniformlyIntroenumerable T := by
      rw [isUniformlyIntroenumerable_iff]
      let R_int : ℕ → List Bool × List Bool → Prop := fun z p ↦
        z.unpair.1 = encode p.1 ∧ z.unpair.2 = 2 ^ encode p.2 ∧
          negStageOk c p.1 ∧ coversPos p.1 p.2
      have hR_int : PrimrecRel R_int :=
        (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))).and
          ((Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
            (Primrec.nat_pow.comp (Primrec.const 2)
              (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))).and
            (((primrecPred_negStageOk c).comp (Primrec.fst.comp Primrec.snd)).and
              (primrecPred_coversPos.comp Primrec.snd)))
      let W_int : Set ℕ := {z | ∃ p : List Bool × List Bool, R_int z p}
      have hW_int : REPred (· ∈ W_int) :=
        (REPred.exists_primcodable hR_int.computablePred.to_re).of_eq fun _ ↦ Iff.rfl
      refine ⟨hT_inf, W_int, hW_int, fun Y hYT hYinf ↦ Set.Subset.antisymm ?_ ?_⟩
      · intro t ht
        rw [mem_enumOp] at ht
        obtain ⟨u, ⟨⟨τ, σ⟩, ht_eq, hu_eq, hneg, hcov⟩, hsub⟩ := ht
        simp only [Nat.unpair_pair] at ht_eq hu_eq
        subst ht_eq hu_eq
        have henc_σ_Y : encode σ ∈ Y := by
          have : (Finset.equivBitIndices (2 ^ encode σ) : Set ℕ) = {encode σ} := by ext w; simp
          rw [this] at hsub
          exact hsub rfl
        obtain ⟨σ', henc_eq, hgood_σ⟩ := hYT henc_σ_Y
        obtain rfl := encode_injective henc_eq
        refine ⟨τ, rfl, goodWord_iff_posCode_and_negStageOk.mpr ⟨?_, hneg⟩⟩
        simp only [posCode, Finset.equivBitIndices.apply_symm_apply, Set.subset_def,
          Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        rintro i ⟨hi_lt, hi_some⟩
        rw [List.getElem?_eq_getElem hi_lt] at hi_some
        have hi_true : τ[i] = true := Option.some.inj hi_some
        obtain ⟨hlen_cov, hcov_get⟩ := hcov
        have hi_σ_lt : i < σ.length := lt_of_lt_of_le hi_lt hlen_cov
        exact (hgood_σ i hi_σ_lt).1 (hcov_get i hi_lt hi_true)
      · obtain ⟨X, hX⟩ := exists_infinite_path_of_infinite_encode hYinf fun t ht ↦
          let ⟨σ, hσ, _⟩ := hYT ht; ⟨σ, hσ⟩
        have hX_good : ∀ m : ℕ, goodWord c B (prefixWord X m) := by
          intro m
          obtain ⟨σ, hσY, hpref⟩ := hX m
          obtain ⟨σ', henc_eq, hgood_σ⟩ := hYT hσY
          obtain rfl := encode_injective henc_eq
          exact goodWord_of_prefix hgood_σ hpref
        have hX_eq : X = setToSeq B := by
          ext i
          cases hXi : X i
          · symm
            rw [setToSeq_apply_eq_false]
            intro hiB
            rw [← hB_eq, mem_enumOp] at hiB
            obtain ⟨u, hu_dom, huBc⟩ := hiB
            obtain ⟨s₀, hs₀⟩ := c.exists_mem_domStage_iff.mpr (Set.mem_ofPred_eq.mp hu_dom)
            let M := max (i + 1) s₀
            let ρ := prefixWord X M
            have hiM : i < ρ.length := by
              rw [length_prefixWord]
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
            have hρi : ρ[i] = false := by rw [getElem_prefixWord, hXi]
            refine (hX_good M i hiM).2 hρi ?_
            rw [mem_enumOp, length_prefixWord]
            refine ⟨u, Finset.mem_coe.mpr (c.monotone_domStage (le_max_right _ _) hs₀),
              fun j hj ↦ ?_⟩
            have hjBc : j ∈ Bᶜ := huBc hj
            have hju : j < u := by
              have hbit : u.testBit j = true := by simpa using hj
              exact j.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit)
            have hu_pair : u ≤ Nat.pair i u := Nat.right_le_pair i u
            have hpair_lt : Nat.pair i u < s₀ := Finset.mem_range.mp (c.domStage_subset_range _ hs₀)
            have hjM : j < ρ.length := by
              rw [length_prefixWord]
              exact (hju.trans_le hu_pair).trans (hpair_lt.trans_le (le_max_right _ _))
            refine ⟨hjM, ?_⟩
            rw [getElem_prefixWord]
            cases hXj : X j with
            | false => rfl
            | true =>
              have hj_lt_M : j < (prefixWord X M).length := hjM
              have hjB : j ∈ B := (hX_good M j hj_lt_M).1 (by rw [getElem_prefixWord, hXj])
              exact absurd hjB hjBc
          · symm
            rw [setToSeq_apply]
            have hi_lt : i < (prefixWord X (i + 1)).length := by simp
            exact (hX_good (i + 1) i hi_lt).1 (by rw [getElem_prefixWord, hXi])
        rintro t ⟨τ, rfl, hgood_τ⟩
        obtain ⟨σ, hσY, hpref⟩ := hX τ.length
        rw [hX_eq] at hpref
        have hcov : coversPos τ σ := by
          refine ⟨by simpa using hpref.length_le, fun i hi htrue ↦ ?_⟩
          have hiB : i ∈ B := (hgood_τ i hi).1 htrue
          have hi_pref : i < (prefixWord (setToSeq B) τ.length).length := by simpa using hi
          rw [← hpref.getElem hi_pref, getElem_prefixWord]
          exact (setToSeq_apply B i).mpr hiB
        rw [mem_enumOp]
        refine ⟨2 ^ encode σ, ⟨(τ, σ), by simp, by simp,
          (goodWord_iff_posCode_and_negStageOk.mp hgood_τ).2, hcov⟩, ?_⟩
        intro w hw
        have hw_eq : w = encode σ := by simpa using hw
        rwa [hw_eq]
    rw [hasUniformlyIntroenumerableEDegree_iff]
    exact ⟨T, hAB.trans (enumerationEquiv_iff.mpr ⟨hBT, hTB⟩), hT_uie⟩

/-- Every uniformly introenumerable enumeration degree is an introenumerable enumeration
degree. -/
theorem hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree {A : Set ℕ}
    (hA : HasUniformlyIntroenumerableEDegree A) : HasIntroenumerableEDegree A := by
  rw [hasUniformlyIntroenumerableEDegree_iff] at hA
  obtain ⟨B, hAB, hB⟩ := hA
  rw [isUniformlyIntroenumerable_iff] at hB
  obtain ⟨hBinf, W, hW, hB⟩ := hB
  rw [hasIntroenumerableEDegree_iff]
  refine ⟨B, hAB, ?_⟩
  rw [isIntroenumerable_iff]
  refine ⟨hBinf, fun Y hY hYinf ↦ ?_⟩
  rw [enumerationReducible_def]
  exact ⟨W, hW, hB Y hY hYinf⟩

/-- Assuming `IntroenumerableToHyperCototalHypothesis`, every introenumerable enumeration degree
is a hyper-cototal enumeration degree. -/
theorem hasHyperCototalEDegree_of_hasIntroenumerableEDegree
    (hGJ : IntroenumerableToHyperCototalHypothesis) {A : Set ℕ}
    (hA : HasIntroenumerableEDegree A) : HasHyperCototalEDegree A := by
  rw [introenumerableToHyperCototalHypothesis_iff] at hGJ
  exact hGJ A hA

/-- Theorem 1.6: the hierarchy of cototal, uniformly introenumerable,
introenumerable, and hyper-cototal enumeration degrees. -/
theorem degree_hierarchy_relations (hGJ : IntroenumerableToHyperCototalHypothesis) :
    (∀ A : Set ℕ, HasCototalEDegree A → HasUniformlyIntroenumerableEDegree A) ∧
    (∀ A : Set ℕ, HasUniformlyIntroenumerableEDegree A → HasIntroenumerableEDegree A) ∧
    (∀ A : Set ℕ, HasIntroenumerableEDegree A → HasHyperCototalEDegree A) :=
  ⟨fun _ ↦ hasUniformlyIntroenumerableEDegree_of_hasCototalEDegree,
   fun _ ↦ hasIntroenumerableEDegree_of_hasUniformlyIntroenumerableEDegree,
   fun _ ↦ hasHyperCototalEDegree_of_hasIntroenumerableEDegree hGJ⟩

/-- Lemma 2.5: every set of hyper-cototal enumeration degree is hyper-cototal. -/
theorem isHyperCototal_of_hasHyperCototalEDegree {A : Set ℕ}
    (hA : HasHyperCototalEDegree A) : IsHyperCototal A := by
  rw [hasHyperCototalEDegree_iff] at hA
  obtain ⟨B, hAB, hB⟩ := hA
  rw [isHyperCototal_iff] at hB ⊢
  obtain ⟨hAB₁, hAB₂⟩ := enumerationEquiv_iff.mp hAB
  exact (hyperEnumerationReducible_of_enumerationReducible hAB₁).trans
    (hB.trans (hyperEnumerationReducible_compl_of_enumerationReducible hAB₂))

end Papers.arxiv_2402_08247
