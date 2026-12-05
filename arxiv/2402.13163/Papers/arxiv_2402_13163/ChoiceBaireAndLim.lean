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

public import Papers.arxiv_2402_13163.ZeroWitnessAndDis

/-!
# Baire Choice Problems and Limit Equivalences

This module defines Baire tree choice `choiceBaire`, unique Baire choice `uniqueChoiceBaire`,
and total Baire choice `totalChoiceBaire`, and establishes the strong Weihrauch equivalences for
the Baire-space limit operator `Problem.lim` under standard Lean axioms for Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Baire-tree primitives `IsBaireTree`, `baireTreeOfStream`, `baireInfinitePaths`, and the
  problems `choiceBaire`, `uniqueChoiceBaire`, and `totalChoiceBaire`.
- Strong Weihrauch equivalences `strongWeihrauchEquiv_lim_limProblem` and
  $\lim \equiv_{\mathrm{sW}} \widehat{\mathrm{LPO}}$
  (`strongWeihrauchEquiv_lim_parallelize_lpoProblem`).

## Main declarations

- `Papers.arxiv_2402_13163.IsBaireTree`, `Papers.arxiv_2402_13163.baireTreeOfStream`,
  `Papers.arxiv_2402_13163.baireInfinitePaths`.
- `Papers.arxiv_2402_13163.choiceBaire`, `Papers.arxiv_2402_13163.uniqueChoiceBaire`,
  `Papers.arxiv_2402_13163.totalChoiceBaire`.
- `Papers.arxiv_2402_13163.strongWeihrauchEquiv_lim_limProblem`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_lim_parallelize_lpoProblem`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 2, lines 339–341 and
  358–368): $\lim \equiv_{\mathrm{sW}} \widehat{\mathrm{LPO}}$,
  $\mathsf{C}_{\mathbb{N}^\mathbb{N}}$, and $\mathsf{UC}_{\mathbb{N}^\mathbb{N}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section ChoiceBaire

/-- Prefix-closed trees on $\mathbb{N}^{<\mathbb{N}}$ (`List ℕ`). -/
def IsBaireTree (T : Set (List ℕ)) : Prop := ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T → u ∈ T
/-- Definitional equality for `IsBaireTree`. -/
theorem isBaireTree_def (T : Set (List ℕ)) :
    IsBaireTree T = ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T → u ∈ T := by rfl
/-- Unfolding equivalence for `IsBaireTree`. -/
@[simp, grind =] theorem isBaireTree_iff {T : Set (List ℕ)} :
    IsBaireTree T ↔ ∀ ⦃u v : List ℕ⦄, u <+: v → v ∈ T → u ∈ T := Iff.rfl

/-- Set of finite words in `List ℕ` encoded as `1` by a characteristic stream `p : ℕ → ℕ`. -/
def baireTreeOfStream (p : ℕ → ℕ) : Set (List ℕ) := {w : List ℕ | p (Encodable.encode w) = 1}
/-- Definitional equality for `baireTreeOfStream`. -/
theorem baireTreeOfStream_def (p : ℕ → ℕ) :
    baireTreeOfStream p = {w : List ℕ | p (Encodable.encode w) = 1} := by rfl
/-- Membership characterization for `baireTreeOfStream`. -/
@[simp, grind =] theorem mem_baireTreeOfStream_iff {p : ℕ → ℕ} {w : List ℕ} :
    w ∈ baireTreeOfStream p ↔ p (Encodable.encode w) = 1 := Iff.rfl

/-- Set of infinite paths through a tree $T \subseteq \mathbb{N}^{<\mathbb{N}}$. -/
def baireInfinitePaths (T : Set (List ℕ)) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ∀ n : ℕ, prefixWord x n ∈ T}
/-- Definitional equality for `baireInfinitePaths`. -/
theorem baireInfinitePaths_def (T : Set (List ℕ)) :
    baireInfinitePaths T = {x : ℕ → ℕ | ∀ n : ℕ, prefixWord x n ∈ T} := by rfl
/-- Membership characterization for `baireInfinitePaths`. -/
@[simp, grind =] theorem mem_baireInfinitePaths_iff {T : Set (List ℕ)} {x : ℕ → ℕ} :
    x ∈ baireInfinitePaths T ↔ ∀ n : ℕ, prefixWord x n ∈ T := Iff.rfl

/-- Baire choice problem $\mathsf{C}_{\mathbb{N}^\mathbb{N}}$: given the $\{0, 1\}$-valued
characteristic function of an ill-founded tree on $\mathbb{N}^{<\mathbb{N}}$, output a path
through it. -/
def choiceBaire : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦
    {x : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p)}⟩
/-- Definitional equality for `choiceBaire`. -/
theorem choiceBaire_def : choiceBaire = ofBaireMulti ⟨fun p ↦
    {x : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p)}⟩ := by rfl
/-- Input representation of `choiceBaire`. -/
@[simp, grind =] theorem choiceBaire_ρX :
    choiceBaire.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `choiceBaire`. -/
@[simp, grind =] theorem choiceBaire_ρY :
    choiceBaire.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `choiceBaire`. -/
@[simp, grind =] theorem toBaire_choiceBaire : choiceBaire.toBaire = choiceBaire :=
  toBaire_ofBaireMulti _
/-- Membership characterization for `choiceBaire.toMultifunction`. -/
@[simp, grind =] theorem mem_choiceBaire_toMultifunction_iff {p x : ℕ → ℕ} :
    x ∈ choiceBaire.toMultifunction p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p) := by simp [choiceBaire]
/-- Domain characterization for `choiceBaire`. -/
theorem mem_choiceBaire_dom_iff {p : ℕ → ℕ} :
    p ∈ choiceBaire.dom ↔
      (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      (baireInfinitePaths (baireTreeOfStream p)).Nonempty := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_choiceBaire_toMultifunction_iff]
  exact ⟨fun ⟨x, hp, hT, hx⟩ ↦ ⟨hp, hT, x, hx⟩, fun ⟨hp, hT, x, hx⟩ ↦ ⟨x, hp, hT, hx⟩⟩

/-- Unique Baire choice problem $\mathsf{UC}_{\mathbb{N}^\mathbb{N}}$: restriction of
$\mathsf{C}_{\mathbb{N}^\mathbb{N}}$ to trees having a unique infinite path. -/
def uniqueChoiceBaire : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦
    {x : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      (∃! y : ℕ → ℕ, y ∈ baireInfinitePaths (baireTreeOfStream p)) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p)}⟩
/-- Definitional equality for `uniqueChoiceBaire`. -/
theorem uniqueChoiceBaire_def : uniqueChoiceBaire = ofBaireMulti ⟨fun p ↦
    {x : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      (∃! y : ℕ → ℕ, y ∈ baireInfinitePaths (baireTreeOfStream p)) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p)}⟩ := by rfl
/-- Input representation of `uniqueChoiceBaire`. -/
@[simp, grind =] theorem uniqueChoiceBaire_ρX :
    uniqueChoiceBaire.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `uniqueChoiceBaire`. -/
@[simp, grind =] theorem uniqueChoiceBaire_ρY :
    uniqueChoiceBaire.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `uniqueChoiceBaire`. -/
@[simp, grind =] theorem toBaire_uniqueChoiceBaire :
    uniqueChoiceBaire.toBaire = uniqueChoiceBaire := toBaire_ofBaireMulti _
/-- Membership characterization for `uniqueChoiceBaire.toMultifunction`. -/
@[simp, grind =] theorem mem_uniqueChoiceBaire_toMultifunction_iff {p x : ℕ → ℕ} :
    x ∈ uniqueChoiceBaire.toMultifunction p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      (∃! y : ℕ → ℕ, y ∈ baireInfinitePaths (baireTreeOfStream p)) ∧
      x ∈ baireInfinitePaths (baireTreeOfStream p) := by simp [uniqueChoiceBaire]
/-- Domain characterization for `uniqueChoiceBaire`. -/
theorem mem_uniqueChoiceBaire_dom_iff {p : ℕ → ℕ} :
    p ∈ uniqueChoiceBaire.dom ↔
      (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      ∃! y : ℕ → ℕ, y ∈ baireInfinitePaths (baireTreeOfStream p) := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_uniqueChoiceBaire_toMultifunction_iff]
  exact ⟨fun ⟨_, hp, hT, hu, _⟩ ↦ ⟨hp, hT, hu⟩,
    fun ⟨hp, hT, y, hy, hu⟩ ↦ ⟨y, hp, hT, ⟨y, hy, hu⟩, hy⟩⟩

/-- Total Baire choice problem
$\mathsf{TC}_{\mathbb{N}^\mathbb{N}} := \mathsf{T}(\mathsf{C}_{\mathbb{N}^\mathbb{N}})$. -/
def totalChoiceBaire : Problem (ℕ → ℕ) (ℕ → ℕ) := totalize choiceBaire
/-- Definitional equality for `totalChoiceBaire`. -/
theorem totalChoiceBaire_def : totalChoiceBaire = totalize choiceBaire := by rfl
/-- Input representation of `totalChoiceBaire`. -/
@[simp, grind =] theorem totalChoiceBaire_ρX : totalChoiceBaire.ρX = Representation.idBaire :=
  (totalize_ρX choiceBaire).trans choiceBaire_ρX
/-- Output representation of `totalChoiceBaire`. -/
@[simp, grind =] theorem totalChoiceBaire_ρY : totalChoiceBaire.ρY = Representation.idBaire :=
  (totalize_ρY choiceBaire).trans choiceBaire_ρY
/-- Baire reflection fixes `totalChoiceBaire`. -/
@[simp, grind =] theorem toBaire_totalChoiceBaire : totalChoiceBaire.toBaire = totalChoiceBaire :=
  toBaire_eq_self totalChoiceBaire_ρX totalChoiceBaire_ρY
/-- Membership characterization for `totalChoiceBaire.toMultifunction`. -/
@[grind =] theorem mem_totalChoiceBaire_toMultifunction_iff {p x : ℕ → ℕ} :
    x ∈ totalChoiceBaire.toMultifunction p ↔
      (p ∈ choiceBaire.dom → x ∈ choiceBaire.toMultifunction p) := by
  rw [totalChoiceBaire_def, mem_totalize_toMultifunction_iff]
/-- Multi-function domain of `totalChoiceBaire` is `Set.univ`. -/
@[simp, grind =] theorem totalChoiceBaire_toMultifunction_dom :
    totalChoiceBaire.toMultifunction.dom = Set.univ := totalize_toMultifunction_dom choiceBaire
/-- Input domain of `totalChoiceBaire` is `Set.univ`. -/
@[grind =] theorem totalChoiceBaire_dom : totalChoiceBaire.dom = Set.univ :=
  totalize_dom choiceBaire
/-- Realizer domain of `totalChoiceBaire` is `Set.univ`. -/
@[simp, grind =] theorem totalChoiceBaire_realizerDom :
    totalChoiceBaire.realizerDom = Set.univ := by
  rw [totalChoiceBaire_def, totalize_realizerDom, choiceBaire_ρX, Representation.idBaire_dom]

end ChoiceBaire

section LimEquiv

/-- The Baire-space limit problem `Problem.lim` is strongly Weihrauch equivalent to
`limProblem`. -/
theorem strongWeihrauchEquiv_lim_limProblem : StrongWeihrauchEquiv Problem.lim limProblem := by
  refine ⟨strongWeihrauchReducible_iff_pointwise.mpr ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ),
      IsType2Computable.id, IsType2Computable.id, fun p x hxp ⟨q₀, hq₀⟩ ↦ ?_⟩,
    strongWeihrauchReducible_iff_pointwise.mpr ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ),
      IsType2Computable.id, IsType2Computable.id, fun p ps hps ⟨q₀, hq₀⟩ ↦ ?_⟩⟩
  · obtain rfl : x = p := by simpa using hxp
    exact ⟨x, Part.mem_some x, unpairSeq x,
      limProblem_ρX ▸ Representation.mem_seqRep_iff.mpr fun _ ↦ by simp, ⟨q₀, by simpa using hq₀⟩,
      fun r y hyr hy_rel ↦ ⟨r, Part.mem_some r, y, by simpa using hyr, by simpa using hy_rel⟩⟩
  · rw [limProblem_ρX] at hps
    obtain rfl : ps = unpairSeq p := funext fun k ↦ by
      simpa using (Representation.mem_seqRep_iff.mp hps) k
    exact ⟨p, Part.mem_some p, p, by simp, ⟨q₀, by simpa using hq₀⟩,
      fun r y hyr hy_rel ↦ ⟨r, Part.mem_some r, y, by simpa using hyr, by simpa using hy_rel⟩⟩

private def limToLpoCand (w : List ℕ) (n idx : ℕ) : Option ℕ :=
  if idx.unpair.2 = 0 ∧ idx.unpair.1.unpair.1 = n ∧ w[idx]? = some 0 then
    some idx.unpair.1.unpair.2.unpair.2
  else none

/-- The Baire-space limit problem `Problem.lim` is strongly Weihrauch equivalent to countably
parallelized Limited Omniscience (`jump.tex:339-340`):
$\lim \equiv_{\mathrm{sW}} \widehat{\mathrm{LPO}}$. -/
theorem strongWeihrauchEquiv_lim_parallelize_lpoProblem :
    StrongWeihrauchEquiv Problem.lim lpoProblem.infParallel := by
  classical
  refine ⟨?_, (strongWeihrauchReducible_lpo_lim.parallelize.trans
      strongWeihrauchReducible_parallelize_lim_lim).trans
      strongWeihrauchEquiv_lim_limProblem.2⟩
  let bound (idx : ℕ) : ℕ :=
    let j := idx.unpair.1; Nat.pair (j.unpair.2.unpair.1 + idx.unpair.2) j.unpair.1 + 1
  have hj : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hn : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hj)
  have hs : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hj)
  have hm : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1.unpair.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp hs)
  have hv : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.1.unpair.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp hs)
  have hd : Computable fun p : List ℕ × ℕ ↦ p.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hbound : Computable bound :=
    have j := Computable.fst.comp (Computable.unpair.comp (Computable.id (α := ℕ)))
    Computable.succ.comp (computable_nat_pair.comp
      (computable_nat_add.comp (Computable.fst.comp (Computable.unpair.comp
          (Computable.snd.comp (Computable.unpair.comp j))))
        (Computable.snd.comp (Computable.unpair.comp Computable.id)))
      (Computable.fst.comp (Computable.unpair.comp j)))
  have hg : Computable₂ fun (w : List ℕ) (idx : ℕ) ↦
      let j := idx.unpair.1
      let n := j.unpair.1; let m := j.unpair.2.unpair.1; let v := j.unpair.2.unpair.2
      if w.getD (Nat.pair (m + idx.unpair.2) n) 0 = v then 0 else 1 :=
    (computable_ite_prop (computable_eq.comp (computable_list_getD0.comp Computable.fst
        (computable_nat_pair.comp (computable_nat_add.comp hm hd) hn)) hv)
      (Computable.const 0) (Computable.const 1)).to₂
  let Φ (p : ℕ → ℕ) (idx : ℕ) : ℕ :=
    let j := idx.unpair.1
    let n := j.unpair.1; let m := j.unpair.2.unpair.1; let v := j.unpair.2.unpair.2
    if untupleStream p (m + idx.unpair.2) n = v then 0 else 1
  have hcand_p : Computable₂ fun wn : List ℕ × ℕ ↦ fun idx : ℕ ↦
      limToLpoCand wn.1 wn.2 idx := by
    let p_w : (List ℕ × ℕ) × ℕ → List ℕ := fun x ↦ x.1.1
    let p_n : (List ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.1.2
    let p_i : (List ℕ × ℕ) × ℕ → ℕ := fun x ↦ x.2
    have hw : Computable p_w := Computable.fst.comp Computable.fst
    have hn' : Computable p_n := Computable.snd.comp Computable.fst
    have hi : Computable p_i := Computable.snd
    have hj' : Computable fun x : (List ℕ × ℕ) × ℕ ↦ (p_i x).unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp hi)
    have hc1 : Computable fun x : (List ℕ × ℕ) × ℕ ↦ decide ((p_i x).unpair.2 = 0) :=
      computable_eq.comp (Computable.snd.comp (Computable.unpair.comp hi)) (Computable.const 0)
    have hc2 : Computable fun x : (List ℕ × ℕ) × ℕ ↦ decide ((p_i x).unpair.1.unpair.1 = p_n x) :=
      computable_eq.comp (Computable.fst.comp (Computable.unpair.comp hj')) hn'
    have hc3 : Computable fun x : (List ℕ × ℕ) × ℕ ↦ decide ((p_w x)[p_i x]? = some 0) :=
      computable_eq.comp (Computable.list_getElem?.comp hw hi) (Computable.const (some 0))
    have hc : Computable fun x : (List ℕ × ℕ) × ℕ ↦
        decide ((p_i x).unpair.2 = 0) &&
          (decide ((p_i x).unpair.1.unpair.1 = p_n x) && decide ((p_w x)[p_i x]? = some 0)) :=
      computable_and.comp hc1 (computable_and.comp hc2 hc3)
    have hval : Computable fun x : (List ℕ × ℕ) × ℕ ↦
        some (p_i x).unpair.1.unpair.2.unpair.2 :=
      Computable.option_some.comp (Computable.snd.comp (Computable.unpair.comp
        (Computable.snd.comp (Computable.unpair.comp hj'))))
    exact ((Computable.cond hc hval (Computable.const none)).of_eq
      (g := fun x : (List ℕ × ℕ) × ℕ ↦ limToLpoCand x.1.1 x.1.2 x.2) fun ⟨⟨w, n⟩, idx⟩ ↦ by
        simp [limToLpoCand, p_w, p_n, p_i, Bool.cond_eq_ite]).to₂
  let step (w : List ℕ) (n : ℕ) : Option ℕ :=
    ((List.range w.length).filterMap fun idx ↦ limToLpoCand w n idx).head?
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    rcases huv with ⟨t, rfl⟩; dsimp only [step] at hb ⊢
    have hcongr : (List.range u.length).filterMap (fun idx ↦ limToLpoCand (u ++ t) n idx) =
        (List.range u.length).filterMap (fun idx ↦ limToLpoCand u n idx) :=
      List.filterMap_congr fun idx hidx ↦ by
        simp only [limToLpoCand, List.getElem?_append_left (List.mem_range.mp hidx)]
    rw [List.length_append, List.range_add, List.filterMap_append, hcongr]
    obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hb; rw [htl]; rfl
  have hstep_p : Computable₂ step :=
    (computable_list_head?.comp (computable_list_filterMap
      (computable_list_range.comp (Computable.list_length.comp Computable.fst)) hcand_p)).to₂
  let K : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep step)
  refine strongWeihrauchReducible_iff_pointwise.mpr ⟨fun p ↦ Part.some (Φ p), K,
    isType2Computable_bounded hbound hg (fun p idx ↦ by
      dsimp only [Φ]
      rw [getD_prefixWord p (by dsimp only [bound]; omega) 0, untupleStream_apply]),
    IsType2Computable.of_step hstep_p hcons
      (fun _ _ ↦ hcons.mem_evalWordMachine_wordMachineOfStep_iff),
    fun p x hxp ⟨q₀, hq₀⟩ ↦ ?_⟩
  obtain rfl : x = p := by simpa using hxp
  have hq₀_mem_lim : q₀ ∈ Problem.lim.toMultifunction x := hq₀
  rw [Problem.lim_toMultifunction, Weihrauch.mem_limMulti_iff, tendsto_pi_nhds] at hq₀
  have hconv : ∀ n, ∃ N, ∀ k ≥ N, untupleStream x k n = q₀ n := fun n ↦ by
    simpa [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop,
      untupleStream_eq_unpairSeq] using hq₀ n
  refine ⟨Φ x, Part.mem_some _, untupleStream (Φ x),
    Representation.mem_seqRep_iff.mpr fun j ↦ by simp [← untupleStream_eq_unpairSeq],
    ⟨fun j ↦ decide (∃ d, untupleStream (Φ x) j d ≠ 0), fun n ↦ by
      rw [mem_lpoProblem_toMultifunction_iff, decide_eq_true_eq]⟩,
    fun r b hbr hb_rel ↦ ?_⟩
  rw [Problem.infParallel_ρY, Representation.mem_seqRep_iff] at hbr
  rw [Problem.infParallel_toMultifunction, Multifunction.mem_infParallel_iff] at hb_rel
  have hb_coord : ∀ n s d, r (Nat.pair (Nat.pair n s) 0) = 0 →
      untupleStream x (s.unpair.1 + d) n = s.unpair.2 := fun n s d hr0 ↦ by
    have hbn := hbr (Nat.pair n s); rw [lpoProblem_ρY, Representation.mem_bool_iff] at hbn
    rcases hbn with ⟨hbf, _⟩ | ⟨_, hr1⟩
    · have hfalse : ¬ ∃ k, untupleStream (Φ x) (Nat.pair n s) k ≠ 0 := by
        have hm := mem_lpoProblem_toMultifunction_iff.mp (hb_rel (Nat.pair n s))
        rw [hbf] at hm; simpa using hm
      push Not at hfalse
      have hd0 := hfalse d; simp only [untupleStream_apply, Φ, Nat.unpair_pair] at hd0
      by_contra hne; simp only [untupleStream_apply] at hne; split_ifs at hd0; simp_all
    · rw [← untupleStream_eq_unpairSeq, untupleStream_apply] at hr1; omega
  have hq₀_mem : q₀ ∈ K r := by
    rw [hcons.mem_evalWordMachine_wordMachineOfStep_iff]; intro n
    obtain ⟨N, hN⟩ := hconv n
    let s₀ := Nat.pair N (q₀ n); let idx₀ := Nat.pair (Nat.pair n s₀) 0; let M := idx₀ + 1
    have hlt_M : idx₀ < (prefixWord r M).length := by rw [length_prefixWord]; omega
    have hr_s₀ : r idx₀ = 0 := by
      have hbn := hbr (Nat.pair n s₀); rw [lpoProblem_ρY, Representation.mem_bool_iff] at hbn
      rcases hbn with ⟨_, hr0⟩ | ⟨hbt, _⟩
      · simpa [idx₀, ← untupleStream_eq_unpairSeq, untupleStream_apply] using hr0
      · obtain ⟨d, hd⟩ := (mem_lpoProblem_toMultifunction_iff.mp (hb_rel (Nat.pair n s₀))).mp hbt
        simp only [untupleStream_apply, Φ, Nat.unpair_pair, s₀] at hd
        exact absurd (hN (N + d) (by omega)) (by split_ifs at hd with heq <;> simp_all)
    have hmem_cand : q₀ n ∈ (List.range (prefixWord r M).length).filterMap
        (fun idx ↦ limToLpoCand (prefixWord r M) n idx) :=
      List.mem_filterMap.mpr ⟨idx₀, List.mem_range.mpr hlt_M, by
        have hget₀ : (prefixWord r M)[idx₀]? = some 0 :=
          (getElem?_prefixWord r (Nat.lt_succ_self _)).trans (congrArg some hr_s₀)
        simp [limToLpoCand, idx₀, s₀, hget₀]⟩
    cases hres : step (prefixWord r M) n with
    | none => exact absurd (List.head?_eq_none_iff.mp hres) (List.ne_nil_of_mem hmem_cand)
    | some v =>
      have hres' : ((List.range (prefixWord r M).length).filterMap
          fun idx ↦ limToLpoCand (prefixWord r M) n idx).head? = some v := hres
      obtain ⟨idx, _, hidx⟩ := List.mem_filterMap.mp (List.mem_of_head? hres')
      dsimp only [limToLpoCand] at hidx; split_ifs at hidx with hc
      obtain ⟨hidx2, hidx1, hget⟩ := hc
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp hget
      rw [getElem_prefixWord] at hval
      let s := idx.unpair.1.unpair.2
      have hidx_eq : Nat.pair (Nat.pair n s) 0 = idx := by
        dsimp only [s]; rw [← hidx1, Nat.pair_unpair, ← hidx2, Nat.pair_unpair]
      have hr_s : r (Nat.pair (Nat.pair n s) 0) = 0 := hidx_eq ▸ hval
      have hv_eq : v = q₀ n := by
        rw [← Option.some.inj hidx]
        exact (hb_coord n s N hr_s).symm.trans (hN (s.unpair.1 + N) (by omega))
      exact ⟨M, hv_eq ▸ hres⟩
  exact ⟨q₀, hq₀_mem, q₀, by simp, hq₀_mem_lim⟩

end LimEquiv

end Papers.arxiv_2402_13163
