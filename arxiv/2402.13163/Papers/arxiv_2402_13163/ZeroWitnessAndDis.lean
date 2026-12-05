module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.Type2Realizers
public import PaperLib.Computability.ComputableAnalysis.Omniscience.Hierarchy

/-!
# Zero-Witness Problem, Characteristic $\Pi^0_2 \to \Pi^0_1$, and Discontinuity Problem

This module defines and studies the benchmark problems $\mathsf{W}$, $\chi_{\Pi^0_2 \to \Pi^0_1}$,
$\mathsf{isFinite}_{\mathbb{S}}$, and $\mathsf{DIS}$ on Baire space under standard Lean axioms for
Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`):

- Zero-witness problem `wPi02Pi01` ($\mathsf{W}$) and its uniform computability
  (`strongWeihrauchReducible_wPi02Pi01_idBaire`).
- Characteristic problem `chiPi02Pi01` ($\chi_{\Pi^0_2 \to \Pi^0_1}$), Neumann–Pauly variant
  `isFiniteSierpinski`, their strong equivalence, and Proposition 4.3
  (`weihrauchEquiv_chiPi02Pi01_totalize_wPi02Pi01`).
- Discontinuity problem `disProblem` ($\mathsf{DIS}$), `weihrauchStrictLt_idBaire_disProblem`,
  `strongWeihrauchReducible_disProblem_llpoProblem`, and
  `weihrauchReducible_disProblem_lpoProblem`.

## Main declarations

- `Papers.arxiv_2402_13163.wPi02Pi01`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_wPi02Pi01_idBaire`,
  `Papers.arxiv_2402_13163.weihrauchReducible_wPi02Pi01_idBaire`.
- `Papers.arxiv_2402_13163.chiPi02Pi01`, `Papers.arxiv_2402_13163.isFiniteSierpinski`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_chiPi02Pi01_isFiniteSierpinski`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_chiPi02Pi01_totalize_wPi02Pi01`.
- `Papers.arxiv_2402_13163.disProblem`,
  `Papers.arxiv_2402_13163.weihrauchStrictLt_idBaire_disProblem`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_disProblem_llpoProblem`,
  `Papers.arxiv_2402_13163.weihrauchReducible_disProblem_lpoProblem`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 3, Definition 3.9 (lines 679–693): zero-witness problem $\mathsf{W}$.
  - Section 3 (lines 1161–1176): discontinuity problem $\mathsf{DIS}$ and
    $\mathsf{DIS} \le_{\mathrm{sW}} \mathrm{LLPO} \le_{\mathrm{W}} \mathrm{LPO}$.
  - Section 4, Definition 4.2 and Proposition 4.3 (lines 1283–1319):
    $\chi_{\Pi^0_2 \to \Pi^0_1}$, $\mathsf{isFinite}_{\mathbb{S}}$, and
    $\chi_{\Pi^0_2 \to \Pi^0_1} \equiv_{\mathrm{W}} \mathsf{T}(\mathsf{W})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section ZeroWitnessProblem

/-- Zero-witness problem $\mathsf{W}_{\Pi^0_2 \to \Pi^0_1}$: given $p : \mathbb{N} \to \mathbb{N}$
with infinitely many zeroes, output a strictly increasing sequence of zero indices. -/
def wPi02Pi01 : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | StrictMono q ∧ ∀ i : ℕ, p (q i) = 0}⟩
/-- Definitional equality for `wPi02Pi01`. -/
theorem wPi02Pi01_def : wPi02Pi01 =
    ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | StrictMono q ∧ ∀ i : ℕ, p (q i) = 0}⟩ := by rfl
/-- Input representation of `wPi02Pi01`. -/
@[simp, grind =] theorem wPi02Pi01_ρX : wPi02Pi01.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `wPi02Pi01`. -/
@[simp, grind =] theorem wPi02Pi01_ρY : wPi02Pi01.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `wPi02Pi01`. -/
@[simp, grind =] theorem toBaire_wPi02Pi01 : wPi02Pi01.toBaire = wPi02Pi01 :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `wPi02Pi01.toMultifunction`. -/
@[simp, grind =] theorem mem_wPi02Pi01_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ wPi02Pi01.toMultifunction p ↔ StrictMono q ∧ ∀ i : ℕ, p (q i) = 0 := by simp [wPi02Pi01]
/-- Domain characterization for `wPi02Pi01`: $p \in \mathrm{dom}(\mathsf{W})$ iff $p$ vanishes
infinitely often. -/
theorem mem_wPi02Pi01_dom_iff {p : ℕ → ℕ} :
    p ∈ wPi02Pi01.dom ↔ ∃ᶠ i in Filter.atTop, p i = 0 := by
  classical rw [Problem.dom_eq, Multifunction.mem_dom_iff, Filter.frequently_atTop]
  simp only [Set.nonempty_def, mem_wPi02Pi01_toMultifunction_iff]
  refine ⟨fun ⟨q, hm, hp⟩ N ↦ ⟨q N, hm.id_le N, hp N⟩, fun hf ↦ ?_⟩
  let q : ℕ → ℕ := Nat.rec (Nat.find (hf 0)) fun _ prev ↦ Nat.find (hf (prev + 1))
  exact ⟨q, strictMono_nat_of_lt_succ fun n ↦ (Nat.find_spec (hf (q n + 1))).1,
    fun | 0 => (Nat.find_spec (hf 0)).2 | n + 1 => (Nat.find_spec (hf (q n + 1))).2⟩

private def zerosWord (w : List ℕ) : List ℕ :=
  (List.range w.length).filterMap fun m ↦ bif decide (w[m]? = some 0) then some m else none

private lemma isPrefixMonotone_zerosWord : IsPrefixMonotone zerosWord :=
  isPrefixMonotone_filterMap_range (fun _ _ huv ↦ huv.length_le) fun _ _ huv _ hm ↦ by
    rcases huv with ⟨t, rfl⟩; rw [List.getElem?_append_left hm]

/-- `wPi02Pi01` is uniformly computable (`wPi02Pi01 ≤_sW idBaire`). -/
theorem strongWeihrauchReducible_wPi02Pi01_idBaire :
    StrongWeihrauchReducible wPi02Pi01 Problem.idBaire := by
  have hc : Computable zerosWord :=
    computable_list_filterMap (computable_list_range.comp Computable.list_length)
      (Computable.cond (computable_eq.comp (Computable.list_getElem?.comp Computable.fst
          Computable.snd) (Computable.const (some 0)))
        (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂
  let R : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine zerosWord
  refine strongWeihrauchReducible_idBaire_iff_exists_isPartialRealizer.mpr
    ⟨R, isType2Computable_iff.mpr ⟨zerosWord, hc, isPrefixMonotone_zerosWord, rfl⟩, ?_⟩
  rw [Problem.isPartialRealizer_iff]; intro p x hxp hne; obtain rfl : x = p := by simpa using hxp
  have hfreq := mem_wPi02Pi01_dom_iff.mp hne
  have hmem_z : ∀ {m : ℕ}, x m = 0 → ∀ n, m < n → m ∈ zerosWord (prefixWord x n) :=
    fun {m} hpm n hmn ↦ mem_filterMap_range_iff.mpr
      ⟨by simp [hmn], by simp [getElem?_prefixWord x hmn, hpm]⟩
  have hlen : ∀ k : ℕ, ∃ n : ℕ, k < (zerosWord (prefixWord x n)).length := fun k ↦ by
    induction k with
    | zero => obtain ⟨m, _, hpm⟩ := Filter.frequently_atTop.mp hfreq 0
              exact ⟨m + 1, List.length_pos_iff_ne_nil.mpr
                (List.ne_nil_of_mem (hmem_z hpm _ (Nat.lt_succ_self m)))⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih; obtain ⟨m, _, hpm⟩ := Filter.frequently_atTop.mp hfreq n
      refine ⟨m + 1, Nat.lt_of_le_of_lt hn (length_lt_of_prefix_of_mem_notMem
        (isPrefixMonotone_iff.mp isPrefixMonotone_zerosWord
          (prefixWord_isPrefix_iff.mpr (by omega : n ≤ m + 1)))
        (hmem_z hpm _ (Nat.lt_succ_self m)) fun h ↦ by
          have := (mem_filterMap_range_iff.mp h).1; simp at this; omega)⟩
  have hdom : (R x).Dom := isPrefixMonotone_zerosWord.evalWordMachine_dom_iff.mpr hlen
  let q := (R x).get hdom; have hq : q ∈ R x := Part.get_mem hdom
  refine ⟨q, hq, q, by simp, mem_wPi02Pi01_toMultifunction_iff.mpr
    ⟨strictMono_of_pairwise_evalWordMachine isPrefixMonotone_zerosWord
      (fun w ↦ pairwise_lt_filterMap_range w.length fun m ↦ decide (w[m]? = some 0)) hq,
    fun i ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := isPrefixMonotone_zerosWord.mem_evalWordMachine_iff_exists_getElem?.mp hq i
  obtain ⟨hlt, hget⟩ := mem_filterMap_range_iff.mp (List.mem_of_getElem? hn)
  rw [length_prefixWord] at hlt; rw [getElem?_prefixWord x hlt] at hget
  exact Option.some.inj (of_decide_eq_true hget)

/-- `wPi02Pi01` Weihrauch reduces to `Problem.idBaire`. -/
theorem weihrauchReducible_wPi02Pi01_idBaire : WeihrauchReducible wPi02Pi01 Problem.idBaire :=
  strongWeihrauchReducible_wPi02Pi01_idBaire.weihrauchReducible

end ZeroWitnessProblem

section CharacteristicPi02Pi01

/-- Characteristic $\Pi^0_2 \to \Pi^0_1$ problem $\chi_{\Pi^0_2 \to \Pi^0_1}$. -/
def chiPi02Pi01 : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∃ᶠ n in Filter.atTop, p n = 0) ↔ ∀ n : ℕ, q n = 0}⟩
/-- Definitional equality for `chiPi02Pi01`. -/
theorem chiPi02Pi01_def : chiPi02Pi01 =
    ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∃ᶠ n in Filter.atTop, p n = 0) ↔ ∀ n : ℕ, q n = 0}⟩ := by
  rfl
/-- Input representation of `chiPi02Pi01`. -/
@[simp, grind =] theorem chiPi02Pi01_ρX : chiPi02Pi01.ρX = Representation.idBaire :=
  ofBaireMulti_ρX _
/-- Output representation of `chiPi02Pi01`. -/
@[simp, grind =] theorem chiPi02Pi01_ρY : chiPi02Pi01.ρY = Representation.idBaire :=
  ofBaireMulti_ρY _
/-- Baire reflection fixes `chiPi02Pi01`. -/
@[simp, grind =] theorem toBaire_chiPi02Pi01 : chiPi02Pi01.toBaire = chiPi02Pi01 :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `chiPi02Pi01.toMultifunction`. -/
@[simp, grind =] theorem mem_chiPi02Pi01_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ chiPi02Pi01.toMultifunction p ↔
      ((∃ᶠ n in Filter.atTop, p n = 0) ↔ ∀ n : ℕ, q n = 0) := by simp [chiPi02Pi01]
/-- Multi-function domain of `chiPi02Pi01` is `Set.univ`. -/
@[simp, grind =] theorem chiPi02Pi01_toMultifunction_dom :
    chiPi02Pi01.toMultifunction.dom = Set.univ := by
  classical ext p; simp only [Multifunction.mem_dom_iff, Set.mem_univ, iff_true]
  by_cases h : ∃ᶠ n in Filter.atTop, p n = 0 <;>
    [exact ⟨fun _ ↦ 0, by simp [h]⟩; exact ⟨fun _ ↦ 1, by simp [h]⟩]
/-- Input domain of `chiPi02Pi01` is `Set.univ`. -/
@[grind =] theorem chiPi02Pi01_dom : chiPi02Pi01.dom = Set.univ := chiPi02Pi01_toMultifunction_dom
/-- Realizer domain of `chiPi02Pi01` is `Set.univ`. -/
@[simp, grind =] theorem chiPi02Pi01_realizerDom : chiPi02Pi01.realizerDom = Set.univ := by
  ext p; simp [Problem.mem_realizerDom_iff, Problem.dom_eq]

/-- Neumann–Pauly variant $\mathsf{isFinite}_{\mathbb{S}}$ testing if $1$ occurs i.o. in $p$. -/
def isFiniteSierpinski : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∃ᶠ n in Filter.atTop, p n = 1) ↔ ∀ n : ℕ, q n = 0}⟩
/-- Definitional equality for `isFiniteSierpinski`. -/
theorem isFiniteSierpinski_def : isFiniteSierpinski =
    ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∃ᶠ n in Filter.atTop, p n = 1) ↔ ∀ n : ℕ, q n = 0}⟩ := by
  rfl
/-- Input representation of `isFiniteSierpinski`. -/
@[simp, grind =] theorem isFiniteSierpinski_ρX :
    isFiniteSierpinski.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `isFiniteSierpinski`. -/
@[simp, grind =] theorem isFiniteSierpinski_ρY :
    isFiniteSierpinski.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `isFiniteSierpinski`. -/
@[simp, grind =] theorem toBaire_isFiniteSierpinski :
    isFiniteSierpinski.toBaire = isFiniteSierpinski := toBaire_ofBaireMulti _
/-- Membership characterization for `isFiniteSierpinski.toMultifunction`. -/
@[simp, grind =] theorem mem_isFiniteSierpinski_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ isFiniteSierpinski.toMultifunction p ↔
      ((∃ᶠ n in Filter.atTop, p n = 1) ↔ ∀ n : ℕ, q n = 0) := by simp [isFiniteSierpinski]
/-- Multi-function domain of `isFiniteSierpinski` is `Set.univ`. -/
@[simp, grind =] theorem isFiniteSierpinski_toMultifunction_dom :
    isFiniteSierpinski.toMultifunction.dom = Set.univ := by
  classical ext p; simp only [Multifunction.mem_dom_iff, Set.mem_univ, iff_true]
  by_cases h : ∃ᶠ n in Filter.atTop, p n = 1 <;>
    [exact ⟨fun _ ↦ 0, by simp [h]⟩; exact ⟨fun _ ↦ 1, by simp [h]⟩]
/-- Input domain of `isFiniteSierpinski` is `Set.univ`. -/
@[grind =] theorem isFiniteSierpinski_dom : isFiniteSierpinski.dom = Set.univ :=
  isFiniteSierpinski_toMultifunction_dom
/-- Realizer domain of `isFiniteSierpinski` is `Set.univ`. -/
@[simp, grind =] theorem isFiniteSierpinski_realizerDom :
    isFiniteSierpinski.realizerDom = Set.univ := by
  ext p; simp [Problem.mem_realizerDom_iff, Problem.dom_eq]

/-- `chiPi02Pi01` is strongly Weihrauch equivalent to `isFiniteSierpinski`. -/
theorem strongWeihrauchEquiv_chiPi02Pi01_isFiniteSierpinski :
    StrongWeihrauchEquiv chiPi02Pi01 isFiniteSierpinski :=
  ⟨strong_baire_of_total chiPi02Pi01_ρX chiPi02Pi01_ρY isFiniteSierpinski_ρX
      isFiniteSierpinski_ρY (isType2Computable_mapCoord (Computable.cond
        (computable_eq.comp Computable.id (Computable.const 0)) (Computable.const 1)
        (Computable.const 0)))
      IsType2Computable.id fun _ _ ↦ ⟨by simp, fun q hq ↦ by simpa [Bool.cond_eq_ite] using hq⟩,
    strong_baire_of_total isFiniteSierpinski_ρX isFiniteSierpinski_ρY chiPi02Pi01_ρX
      chiPi02Pi01_ρY (isType2Computable_mapCoord (Computable.cond
        (computable_eq.comp Computable.id (Computable.const 1)) (Computable.const 0)
        (Computable.const 1)))
      IsType2Computable.id fun _ _ ↦ ⟨by simp, fun q hq ↦ by simpa [Bool.cond_eq_ite] using hq⟩⟩

/-- `chiPi02Pi01` is Weihrauch equivalent to `isFiniteSierpinski`. -/
theorem weihrauchEquiv_chiPi02Pi01_isFiniteSierpinski :
    WeihrauchEquiv chiPi02Pi01 isFiniteSierpinski :=
  strongWeihrauchEquiv_chiPi02Pi01_isFiniteSierpinski.weihrauchEquiv

private def chiToTotCand (w : List ℕ) (m : ℕ) : Bool :=
  decide (w.getD (2 * m) 1 = 0) || (List.range m).any fun i ↦ !decide (w.getD (2 * i + 1) 0 = 0)

private def chiToTotMach (w : List ℕ) : List ℕ :=
  (List.range (w.length / 2)).filterMap fun m ↦ bif chiToTotCand w m then some m else none

private lemma isPrefixMonotone_chiToTotMach : IsPrefixMonotone chiToTotMach :=
  isPrefixMonotone_filterMap_range (fun _ _ huv ↦ Nat.div_le_div_right huv.length_le)
    fun u _ huv m hm ↦ by
      rcases huv with ⟨t, rfl⟩
      have h1 : (u ++ t).getD (2 * m) 1 = u.getD (2 * m) 1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * m < u.length)]
      have h2 : ((List.range m).any fun i ↦ !decide ((u ++ t).getD (2 * i + 1) 0 = 0)) =
          (List.range m).any fun i ↦ !decide (u.getD (2 * i + 1) 0 = 0) := by
        rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range]
        exact exists_congr fun i ↦ and_congr_right fun hi ↦ by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : 2 * i + 1 < u.length)]
      simp only [chiToTotCand, h1, h2]

private def totWToChiStep (w : List ℕ) (n : ℕ) : Option ℕ :=
  (w[2 * n + 1]?).bind fun qn ↦ (w[2 * (n + 1) + 1]?).bind fun qn1 ↦
    (w[2 * qn]?).map fun pqn ↦ bif decide (qn < qn1) && decide (pqn = 0) then 0 else 1

/-- **Proposition 4.3** (`jump.tex:1300-1319`): $\chi_{\Pi^0_2 \to \Pi^0_1} \equiv_{\mathrm{W}}
\mathsf{T}(\mathsf{W})$. -/
theorem weihrauchEquiv_chiPi02Pi01_totalize_wPi02Pi01 :
    WeihrauchEquiv chiPi02Pi01 (totalize wPi02Pi01) := by
  refine ⟨?_, ?_⟩
  · have hcomp : Computable₂ totWToChiStep :=
      (Computable.option_bind (Computable.list_getElem?.comp Computable.fst
        (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd)))
        (Computable.option_bind (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (Computable.succ.comp (Computable.snd.comp Computable.fst)))))
          (Computable.option_map (Computable.list_getElem?.comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (computable_nat_mul.comp (Computable.const 2) (Computable.snd.comp Computable.fst)))
            (Computable.cond (computable_and.comp
              (computable_nat_lt.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
                (Computable.snd.comp Computable.fst))
              (computable_eq.comp Computable.snd (Computable.const 0)))
              (Computable.const 0) (Computable.const 1)).to₂).to₂).to₂)
    have hcons : IsPrefixConsistent totWToChiStep :=
        isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
      dsimp only [totWToChiStep] at hb ⊢
      obtain ⟨qn, hqn, hb₁⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨qn1, hqn1, hb₂⟩ := Option.bind_eq_some_iff.mp hb₁
      obtain ⟨pqn, hpqn, rfl⟩ := Option.map_eq_some_iff.mp hb₂
      have hm : ∀ {k a}, u[k]? = some a → v[k]? = some a := fun {k a} h ↦ by
        rcases huv with ⟨t, rfl⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
      simp [hm hqn, hm hqn1, hm hpqn]
    let K₁ : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep totWToChiStep)
    refine (weihrauchReducible_baire_iff chiPi02Pi01_ρX chiPi02Pi01_ρY
      (totalize_ρX _ |>.trans wPi02Pi01_ρX) (totalize_ρY _ |>.trans wPi02Pi01_ρY)).mpr
      ⟨PFun.id (ℕ → ℕ), K₁, IsType2Computable.id,
        IsType2Computable.of_step hcomp hcons
          (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff),
        fun p _ ↦ ⟨p, Part.mem_some p, by simp, fun q hq ↦ ?_⟩⟩
    let t : ℕ → ℕ := fun n ↦ bif decide (q n < q (n + 1)) && decide (p (q n) = 0) then 0 else 1
    have ht_mem : t ∈ K₁ (pairStream p q) := by
      rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]; intro n
      let N := max (2 * (n + 1) + 2) (2 * q n + 1)
      exact ⟨N, by simp only [totWToChiStep, getElem?_prefixWord _ (by omega : 2 * n + 1 < N),
        getElem?_prefixWord _ (by omega : 2 * (n + 1) + 1 < N),
        getElem?_prefixWord _ (by omega : 2 * q n < N), pairStream_two_mul,
        pairStream_two_mul_add_one, Option.bind_some, Option.map_some]; rfl⟩
    refine ⟨t, ht_mem, mem_chiPi02Pi01_toMultifunction_iff.mpr ⟨fun hf n ↦ ?_, fun ht ↦ ?_⟩⟩
    · obtain ⟨hm, hpq⟩ := mem_wPi02Pi01_toMultifunction_iff.mp
        (mem_totalize_toMultifunction_iff.mp hq (mem_wPi02Pi01_dom_iff.mpr hf))
      simp [t, hm (Nat.lt_succ_self n), hpq n]
    · refine mem_wPi02Pi01_dom_iff.mp ⟨q, mem_wPi02Pi01_toMultifunction_iff.mpr
        ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩⟩ <;>
        (have htn := ht n; dsimp only [t] at htn; simp_all)
  · have hget1 : Computable fun wm : List ℕ × ℕ ↦ wm.1.getD (2 * wm.2) 1 :=
      (Primrec.list_getD 1).to_comp.comp Computable.fst
        (computable_nat_mul.comp (Computable.const 2) Computable.snd)
    have hmach : Computable chiToTotMach := computable_list_filterMap
      (computable_list_range.comp (Computable.nat_div2.comp Computable.list_length))
      (Computable.cond (computable_or.comp (computable_eq.comp hget1 (Computable.const 0))
        (computable_list_any (computable_list_range.comp Computable.snd)
          (computable_not.comp (computable_eq.comp (computable_list_getD0.comp
            (Computable.fst.comp Computable.fst) (Computable.succ.comp
              (computable_nat_mul.comp (Computable.const 2) Computable.snd)))
            (Computable.const 0))).to₂))
        (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂ |>.of_eq
      fun w ↦ by simp [chiToTotMach, chiToTotCand, Nat.div2_val]
    let K₂ : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine chiToTotMach
    refine (weihrauchReducible_baire_iff (totalize_ρX _ |>.trans wPi02Pi01_ρX)
      (totalize_ρY _ |>.trans wPi02Pi01_ρY) chiPi02Pi01_ρX chiPi02Pi01_ρY).mpr
      ⟨PFun.id (ℕ → ℕ), K₂, IsType2Computable.id, isType2Computable_iff.mpr
        ⟨chiToTotMach, hmach, isPrefixMonotone_chiToTotMach, rfl⟩,
        fun p _ ↦ ⟨p, Part.mem_some p, by simp, fun q hq ↦ ?_⟩⟩
    rw [mem_chiPi02Pi01_toMultifunction_iff] at hq
    have hmem_m : ∀ {N m : ℕ}, m < N →
        (m ∈ chiToTotMach (prefixWord (pairStream p q) (2 * N)) ↔
          p m = 0 ∨ ∃ i < m, q i ≠ 0) := fun {N m} hm ↦ by
      rw [chiToTotMach, mem_filterMap_range_iff, length_prefixWord, show 2 * N / 2 = N by omega,
        and_iff_right hm, chiToTotCand, getD_prefixWord _ (by omega) 1, pairStream_two_mul]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact or_congr_right (exists_congr fun i ↦ and_congr_right fun hi ↦ by
        rw [getD_prefixWord _ (by omega) 0, pairStream_two_mul_add_one])
    have hfc : ∀ N : ℕ, ∃ m ≥ N, p m = 0 ∨ ∃ i < m, q i ≠ 0 := fun N ↦ by
      classical by_cases hqz : ∀ i : ℕ, q i = 0
      · obtain ⟨m, hm, hpm⟩ := Filter.frequently_atTop.mp (hq.mpr hqz) N; exact ⟨m, hm, .inl hpm⟩
      · push Not at hqz; obtain ⟨i₀, hi₀⟩ := hqz
        exact ⟨max N (i₀ + 1), le_max_left _ _, .inr ⟨i₀, by omega, hi₀⟩⟩
    have hlen : ∀ k : ℕ, ∃ n : ℕ, k < (chiToTotMach (prefixWord (pairStream p q) n)).length := by
      have hl : ∀ k : ℕ, ∃ N : ℕ,
          k < (chiToTotMach (prefixWord (pairStream p q) (2 * N))).length := fun k ↦ by
        induction k with
        | zero =>
          obtain ⟨m, _, hm_ok⟩ := hfc 0
          exact ⟨m + 1, List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem
            ((hmem_m (Nat.lt_succ_self m)).mpr hm_ok))⟩
        | succ k ih =>
          obtain ⟨N, hN⟩ := ih; obtain ⟨m, _, hm_ok⟩ := hfc N
          exact ⟨m + 1, Nat.lt_of_le_of_lt hN (length_lt_of_prefix_of_mem_notMem
            (isPrefixMonotone_iff.mp isPrefixMonotone_chiToTotMach
              (prefixWord_isPrefix_iff.mpr (by omega : 2 * N ≤ 2 * (m + 1))))
            ((hmem_m (Nat.lt_succ_self m)).mpr hm_ok) fun h ↦ by
              have := (mem_filterMap_range_iff.mp h).1; simp at this; omega)⟩
      intro k; obtain ⟨N, hN⟩ := hl k; exact ⟨2 * N, hN⟩
    have hdom : (K₂ (pairStream p q)).Dom :=
      isPrefixMonotone_chiToTotMach.evalWordMachine_dom_iff.mpr hlen
    let r := (K₂ (pairStream p q)).get hdom
    have hr_mem : r ∈ K₂ (pairStream p q) := Part.get_mem _
    refine ⟨r, hr_mem, mem_totalize_toMultifunction_iff.mpr fun hp_dom ↦
      mem_wPi02Pi01_toMultifunction_iff.mpr
        ⟨strictMono_of_pairwise_evalWordMachine isPrefixMonotone_chiToTotMach
          (fun w ↦ pairwise_lt_filterMap_range (w.length / 2) (chiToTotCand w)) hr_mem,
        fun i ↦ ?_⟩⟩
    obtain ⟨n, hn⟩ :=
      isPrefixMonotone_chiToTotMach.mem_evalWordMachine_iff_exists_getElem?.mp hr_mem i
    have hr_in := List.mem_of_getElem? (isPrefixMonotone_chiToTotMach.getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (show n ≤ 2 * (n + 1) by omega)) hn)
    have hr_lt : r i < n + 1 := by
      have := (mem_filterMap_range_iff.mp hr_in).1; rw [length_prefixWord] at this; omega
    exact ((hmem_m hr_lt).mp hr_in).elim id fun ⟨j, _, hqj⟩ ↦
      absurd (hq.mp (mem_wPi02Pi01_dom_iff.mp hp_dom) j) hqj

end CharacteristicPi02Pi01

section DiscontinuityProblem

/-- Discontinuity problem $\mathsf{DIS}$: given $p \in \mathbb{N}^\mathbb{N}$, output any stream
$q \neq \mathsf{U}(p)$. -/
noncomputable def disProblem : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | q ∉ univType2 p}⟩
/-- Definitional equality for `disProblem`. -/
theorem disProblem_def :
    disProblem = ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | q ∉ univType2 p}⟩ := by rfl
/-- Input representation of `disProblem`. -/
@[simp, grind =] theorem disProblem_ρX :
    disProblem.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `disProblem`. -/
@[simp, grind =] theorem disProblem_ρY :
    disProblem.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `disProblem`. -/
@[simp, grind =] theorem toBaire_disProblem : disProblem.toBaire = disProblem :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `disProblem.toMultifunction`. -/
@[simp, grind =] theorem mem_disProblem_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ disProblem.toMultifunction p ↔ q ∉ univType2 p := by simp [disProblem]
/-- Multi-function domain of `disProblem` is `Set.univ`. -/
@[simp, grind =] theorem disProblem_toMultifunction_dom :
    disProblem.toMultifunction.dom = Set.univ := by
  classical ext p; simp only [Multifunction.mem_dom_iff, Set.mem_univ, iff_true]
  by_cases h : (fun _ : ℕ ↦ 0) ∈ univType2 p
  · exact ⟨fun _ ↦ 1, mem_disProblem_toMultifunction_iff.mpr fun h1 ↦ by
      have := congrFun (Part.mem_unique h h1) 0; omega⟩
  · exact ⟨fun _ ↦ 0, mem_disProblem_toMultifunction_iff.mpr h⟩
/-- Input domain of `disProblem` is `Set.univ`. -/
@[grind =] theorem disProblem_dom : disProblem.dom = Set.univ := disProblem_toMultifunction_dom
/-- Realizer domain of `disProblem` is `Set.univ`. -/
@[simp, grind =] theorem disProblem_realizerDom : disProblem.realizerDom = Set.univ := by
  ext p; simp [Problem.mem_realizerDom_iff, Problem.dom_eq]

/-- Strict Weihrauch separation $\mathrm{id}_{\mathbb{N}^\mathbb{N}} <_{\mathrm{W}} \mathsf{DIS}$.
-/
theorem weihrauchStrictLt_idBaire_disProblem : WeihrauchStrictLt Problem.idBaire disProblem := by
  refine ⟨weihrauchReducible_idBaire_of_realizerDom_eq_univ disProblem_realizerDom, fun hred ↦ ?_⟩
  obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
  obtain ⟨e, he⟩ := exists_evalType2_eq hcR
  have hne : (disProblem.toMultifunction (fun _ ↦ e)).Nonempty := by
    rw [← Multifunction.mem_dom_iff, disProblem_toMultifunction_dom]; trivial
  obtain ⟨q, hqR, y, hyq, hy⟩ :=
    Problem.isPartialRealizer_iff.mp hR (p := fun _ ↦ e) (x := fun _ ↦ e) (by simp) hne
  rw [(by simpa using hyq : y = q), mem_disProblem_toMultifunction_iff] at hy
  exact hy (by simpa [univType2_def, tailStream_def, he] using hqR)

private def disFirstHeadVal (w : List ℕ) (n : ℕ) : Option ℕ :=
  let at_k k := (wordMachineType2 (w.getD 0 0) (w.tail.take k))[0]?
  bif decide (n = 0) then at_k 0 else bif (at_k (n - 1)).isSome then none else at_k n

private def disLlpoVal (w : List ℕ) (k : ℕ) : ℕ :=
  Option.casesOn (disFirstHeadVal w k.div2) 0 fun v ↦
    bif decide (v = 0) then (!k.bodd).toNat else k.bodd.toNat

private lemma disFirstHeadVal_eq_some_iff (p : ℕ → ℕ) {n m v : ℕ} (hnm : n ≤ m) :
    disFirstHeadVal (prefixWord p (m + 2)) n = some v ↔
      (wordMachineType2 (p 0) (prefixWord (tailStream p) n))[0]? = some v ∧
        ∀ j < n, (wordMachineType2 (p 0) (prefixWord (tailStream p) j))[0]? = none := by
  have hat : ∀ k ≤ m + 1,
      (wordMachineType2 ((prefixWord p (m + 2)).getD 0 0)
        ((prefixWord p (m + 2)).tail.take k))[0]? =
      (wordMachineType2 (p 0) (prefixWord (tailStream p) k))[0]? := fun k hk ↦ by
    have ht : (prefixWord p (m + 2)).tail = prefixWord (tailStream p) (m + 1) := by
      simp [prefixWord_def, List.ofFn_succ, tailStream_def]
    rw [getD_prefixWord p (by omega : 0 < m + 2) 0, ht, take_prefixWord_of_le (tailStream p) hk]
  dsimp only [disFirstHeadVal]; cases n with
  | zero => rw [hat 0 (by omega)]; simp
  | succ n' =>
    simp only [Nat.add_one_ne_zero, decide_false, Bool.cond_false, Nat.add_sub_cancel]
    rw [hat n' (by omega), hat (n' + 1) (by omega)]
    cases hprev : (wordMachineType2 (p 0) (prefixWord (tailStream p) n'))[0]? with
    | some _ =>
      simp only [Option.isSome_some, Bool.cond_true, reduceCtorEq, false_iff, not_and, not_forall]
      exact fun _ ↦ ⟨n', Nat.lt_succ_self n', by simp [hprev]⟩
    | none =>
      simp only [Option.isSome_none, Bool.cond_false]
      refine ⟨fun h ↦ ⟨h, fun j hj ↦ ?_⟩, fun ⟨h, _⟩ ↦ h⟩
      by_contra hne; obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
      have hm := (isPrefixMonotone_wordMachineType2 (p 0)).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (Nat.lt_succ_iff.mp hj)) hb
      rw [hprev] at hm; cases hm

/-- Discontinuity problem strongly Weihrauch reduces to Lesser Limited Omniscience:
$\mathsf{DIS} \le_{\mathrm{sW}} \mathrm{LLPO}$. -/
theorem strongWeihrauchReducible_disProblem_llpoProblem :
    StrongWeihrauchReducible disProblem llpoProblem := by
  have hda : Computable₂ fun (w : List ℕ) (n : ℕ) ↦
      (wordMachineType2 (w.getD 0 0) (w.tail.take n))[0]? :=
    (Computable.list_getElem?.comp (computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 0))
      (computable_list_take.comp Computable.snd (computable_list_tail.comp Computable.fst)))
      (Computable.const 0)).to₂
  have hfh : Computable₂ disFirstHeadVal :=
    (Computable.cond (computable_eq.comp Computable.snd (Computable.const 0))
      (hda.comp Computable.fst (Computable.const 0))
      (Computable.cond (computable_option_isSome.comp (hda.comp Computable.fst
        (Computable.pred.comp Computable.snd))) (Computable.const none) hda)).to₂
  have hval : Computable₂ disLlpoVal :=
    (Computable.option_casesOn (hfh.comp Computable.fst (Computable.nat_div2.comp Computable.snd))
      (Computable.const 0) (Computable.cond (computable_eq.comp Computable.snd (Computable.const 0))
        (computable_bool_toNat.comp (computable_not.comp (Computable.nat_bodd.comp
          (Computable.snd.comp Computable.fst))))
        (computable_bool_toNat.comp (Computable.nat_bodd.comp
          (Computable.snd.comp Computable.fst)))).to₂).to₂
  let hp (p : ℕ → ℕ) (k : ℕ) : ℕ := disLlpoVal (prefixWord p (k.div2 + 2)) k
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨fun p ↦ Part.some (hp p),
    fun r ↦ Part.some fun _ ↦ r 0,
    isType2Computable_bounded (Computable.succ.comp (Computable.succ.comp Computable.nat_div2))
      hval (fun _ _ ↦ rfl), isType2Computable_precomp (Computable.const 0), fun p x hxp _ ↦ ?_⟩
  obtain rfl : x = p := by simpa using hxp
  have hinj : ∀ {n₁ m₁ v₁ n₂ m₂ v₂ : ℕ}, n₁ ≤ m₁ → n₂ ≤ m₂ →
      disFirstHeadVal (prefixWord x (m₁ + 2)) n₁ = some v₁ →
      disFirstHeadVal (prefixWord x (m₂ + 2)) n₂ = some v₂ → n₁ = n₂ ∧ v₁ = v₂ := by
    intro n₁ m₁ v₁ n₂ m₂ v₂ h₁ h₂ hv₁ hv₂
    obtain ⟨ha₁, hn₁⟩ := (disFirstHeadVal_eq_some_iff x h₁).mp hv₁
    obtain ⟨ha₂, hn₂⟩ := (disFirstHeadVal_eq_some_iff x h₂).mp hv₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have := hn₂ n₁ hlt; rw [ha₁] at this; cases this
    · exact ⟨rfl, Option.some.inj (ha₁.symm.trans ha₂)⟩
    · have := hn₁ n₂ hgt; rw [ha₂] at this; cases this
  have hdom : IsAtMostOneNonzero (hp x) := isAtMostOneNonzero_iff.mpr fun k₁ k₂ hk₁ hk₂ ↦ by
    dsimp only [hp, disLlpoVal] at hk₁ hk₂
    cases hf₁ : disFirstHeadVal (prefixWord x (k₁.div2 + 2)) k₁.div2 with
    | none => simp [hf₁] at hk₁
    | some v₁ =>
      cases hf₂ : disFirstHeadVal (prefixWord x (k₂.div2 + 2)) k₂.div2 with
      | none => simp [hf₂] at hk₂
      | some v₂ =>
        obtain ⟨hd, hv⟩ := hinj le_rfl le_rfl hf₁ hf₂; subst hv
        have hb : k₁.bodd = k₂.bodd := by
          simp only [hf₁] at hk₁; simp only [hf₂] at hk₂
          by_cases hv0 : v₁ = 0 <;> cases hb₁ : k₁.bodd <;> cases hb₂ : k₂.bodd <;>
            simp [hv0, hb₁, hb₂] at hk₁ hk₂ ⊢
        have h1 := Nat.bodd_add_div2 k₁; have h2 := Nat.bodd_add_div2 k₂; rw [hd, hb] at h1; omega
  refine ⟨hp x, Part.mem_some _, hp x, by simp,
    (by rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq, llpoProblem_dom]; exact hdom),
    fun r b hbr hbrel ↦ ⟨fun _ ↦ r 0, Part.mem_some _, fun _ ↦ r 0, by simp,
      mem_disProblem_toMultifunction_iff.mpr fun hmem ↦ ?_⟩⟩
  classical
  have hex :
      ∃ n : ℕ, (wordMachineType2 (x 0) (prefixWord (tailStream x) n))[0]? = some (r 0) :=
    (mem_evalType2_iff_exists_getElem? (q := fun _ ↦ r 0)).mp
      (by simpa [univType2_def] using hmem) 0
  let n₀ := Nat.find hex
  have hn₀ : disFirstHeadVal (prefixWord x (n₀ + 2)) n₀ = some (r 0) :=
    (disFirstHeadVal_eq_some_iff x le_rfl).mpr ⟨Nat.find_spec hex, fun j hj ↦ by
      by_contra hne; obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.mp hne
      have hmax := (isPrefixMonotone_wordMachineType2 (x 0)).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_left j n₀)) hb'
      have hmax' := (isPrefixMonotone_wordMachineType2 (x 0)).getElem?_eq_some
        (prefixWord_isPrefix_iff.mpr (le_max_right j n₀)) (Nat.find_spec hex)
      exact Nat.find_min hex hj ((Option.some.inj (hmax.symm.trans hmax')) ▸ hb')⟩
  rw [llpoProblem_ρY, Representation.mem_bool_iff] at hbr
  rcases hbr with ⟨rfl, hr0⟩ | ⟨rfl, hr1⟩
  · have hz := (false_mem_llpoProblem_toMultifunction_iff.mp hbrel).2 n₀
    dsimp only [hp, disLlpoVal] at hz; simp [Nat.div2_val, Nat.bodd_mul, hn₀, hr0] at hz
  · have hz := (true_mem_llpoProblem_toMultifunction_iff.mp hbrel).2 n₀
    dsimp only [hp, disLlpoVal] at hz; simp [Nat.div2_val, Nat.bodd_mul, hn₀, hr1] at hz

/-- Discontinuity problem Weihrauch reduces to Limited Omniscience:
$\mathsf{DIS} \le_{\mathrm{W}} \mathrm{LPO}$. -/
theorem weihrauchReducible_disProblem_lpoProblem : WeihrauchReducible disProblem lpoProblem :=
  strongWeihrauchReducible_disProblem_llpoProblem.weihrauchReducible.trans
    weihrauchReducible_llpo_lpo

end DiscontinuityProblem

end Papers.arxiv_2402_13163
