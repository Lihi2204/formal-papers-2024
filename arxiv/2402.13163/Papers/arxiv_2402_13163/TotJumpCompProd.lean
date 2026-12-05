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

public import Papers.arxiv_2402_13163.TotJump
public import Papers.arxiv_2402_13163.CompositionalProduct
public import Papers.arxiv_2402_13163.ChoiceBaireAndLim

/-!
# $\Sigma^1_1$ Non-Definability, Compositional-Product Jump, and Total-Functional Criteria

This module formalizes Remark 3.6, Theorem 3.10, Theorem 3.12, and Corollary 3.13 under standard
Lean axioms for Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch
degrees* (`arXiv:2402.13163v2`):

- Remark 3.6 (`IsLightfaceSigma11Rel`, `sigma11ChoiceBaire`,
  `strongWeihrauchReducible_of_isLightfaceSigma11Rel`,
  `strongWeihrauchEquiv_sigma11ChoiceBaire_choiceBaire`,
  `not_weihrauchStrictLt_choiceBaire_of_isLightfaceSigma11Rel`): any Baire-space problem with a
  lightface $\Sigma^1_1$ graph strongly Weihrauch reduces to `choiceBaire`, so no jump operator on
  `WeihrauchDegree` can arise from an operator giving a lightface $\Sigma^1_1$ graph on
  `choiceBaire`.
- Theorem 3.10 (`weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_right`,
  `weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_left`):
  $\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}(\mathsf{W} * f * \mathsf{W})$ for both
  parenthesizations of the compositional product.
- Corollary 3.13 (`weihrauchEquiv_totJump_totalize_of_total_simulation`) and Theorem 3.12
  (`weihrauchEquiv_totJump_totalize_of_index_maps`): total-functional criteria implying
  $\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}f$.

## Main declarations

- `Papers.arxiv_2402_13163.IsLightfaceSigma11Rel`,
  `Papers.arxiv_2402_13163.sigma11ChoiceBaire`,
  `Papers.arxiv_2402_13163.strongWeihrauchReducible_of_isLightfaceSigma11Rel`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_sigma11ChoiceBaire_choiceBaire`,
  `Papers.arxiv_2402_13163.not_weihrauchStrictLt_choiceBaire_of_isLightfaceSigma11Rel`.
- `Papers.arxiv_2402_13163.strongWeihrauchEquiv_totalize_compProd_assoc`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_right`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_left`.
- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_of_total_simulation`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_totalize_of_index_maps`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 3
  `\label{sec:tot-jump}`, lines 586–595, 695–741, and 836–886): Remark 3.6
  (`\thlabel{rem:no_sigma11_def}`), Theorem 3.10 (`\thlabel{thm:jump=w*f*w}`), Theorem 3.12
  (`\thlabel{thm:totjump=totalization}`), and Corollary 3.13 (`\thlabel{thm:jump=tot}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section Helpers

private lemma isType2Computable_some_comp {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : IsType2Computable (fun p ↦ Part.some (g p)))
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (g (f p))) := by
  simpa only [Part.bind_some] using hg.comp hf

private lemma isType2Computable_comp_some (F : (ℕ → ℕ) →. (ℕ → ℕ))
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ F (g p)) := by
  have heq : (fun p ↦ (Part.some (g p)).bind fun x ↦ F x) = fun p ↦ F (g p) :=
    funext fun p ↦ Part.bind_some (g p) F
  exact heq ▸ hF.comp hg

private lemma isType2Computable_map_some {f : (ℕ → ℕ) → (ℕ → ℕ)} {G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun q ↦ Part.some (f q))) (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).map f) := by
  have h := hf.comp hG
  rwa [show (fun p ↦ (G p).bind fun q ↦ Part.some (f q)) = fun p ↦ (G p).map f from
    funext fun _ ↦ Part.ext fun _ ↦ by simp [eq_comm]] at h

private lemma isType2Computable_pair_some_left {f : (ℕ → ℕ) → (ℕ → ℕ)}
    {G : (ℕ → ℕ) →. (ℕ → ℕ)} (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).map fun q ↦ pairStream (f p) q) := by
  have h := hf.pair hG
  rwa [show (fun p ↦ (Part.some (f p)).bind fun x ↦ (G p).map (pairStream x)) =
    fun p ↦ (G p).map fun q ↦ pairStream (f p) q from funext fun _ ↦ by simp] at h

private lemma isType2Computable_pair_some_right {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ (F p).map fun q ↦ pairStream q (g p)) := by
  have h := hF.pair hg
  rwa [show (fun p ↦ (F p).bind fun x ↦ (Part.some (g p)).map (pairStream x)) =
    fun p ↦ (F p).map fun q ↦ pairStream q (g p) from
    funext fun _ ↦ Part.ext fun _ ↦ by simp [eq_comm]] at h

private lemma isType2Computable_evalCont_of_some {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : IsType2Computable (fun p ↦ Part.some (f p)))
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ evalCont (f p) (g p)) := by
  have h := isType2Computable_comp_some (fun pq ↦ evalCont (fstStream pq) (sndStream pq))
    isType2Computable_evalCont_pair (isType2Computable_some_pair hf hg)
  simpa only [fstStream_pairStream, sndStream_pairStream] using h

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

private lemma isType2Computable_prependTag_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p c) (g p))) := by
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (prependTag (u 0) (sndStream u))) := by
    let gStep : List ℕ → ℕ → ℕ := fun w i ↦
      if i = 0 then w.getD 0 0 else w.getD (2 * (i - 1) + 1) 0
    have hgStep : Computable₂ gStep :=
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
        (computable_list_getD0.comp Computable.fst (Computable.const 0))
        (computable_list_getD0.comp Computable.fst
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (Computable.pred.comp Computable.snd))))).to₂
    refine isType2Computable_bounded (bound := fun i ↦ 2 * i + 2)
      (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        Computable.id))) hgStep fun u i ↦ ?_
    cases i with
    | zero =>
      dsimp only [gStep]
      simp only [↓reduceIte, getD_prefixWord u (by omega : 0 < 2) 0, prependTag_zero]
    | succ m =>
      dsimp only [gStep]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        getD_prefixWord u (by omega : 2 * m + 1 < 2 * (m + 1) + 2) 0,
        prependTag_succ, sndStream_apply]
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const c)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p c) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p c) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p c) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_evalType2_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p c) (g p)) := by
  have hut : IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) :=
    (funext univType2_def : univType2 = fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) ▸
      isType2Computable_univType2
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some _ hut (isType2Computable_prependTag_coord c hg)

private lemma filterMap_range_prefix_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) :
    (List.range L₁).filterMap g₁ <+: (List.range L₂).filterMap g₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  exact List.prefix_append _ _

private lemma head?_filterMap_range_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) {b : β}
    (hb : ((List.range L₁).filterMap g₁).head? = some b) :
    ((List.range L₂).filterMap g₂).head? = some b := by
  rcases filterMap_range_prefix_of_le hL hg with ⟨zs, hzs⟩
  rw [← hzs]; cases hxs : (List.range L₁).filterMap g₁ with
  | nil => simp [hxs] at hb
  | cons a _ => simpa [hxs] using hb

private def evenSubword (w : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ w.getD (2 * j) 0

private def oddSubword (w : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ w.getD (2 * j + 1) 0

private lemma computable_evenSubword : Computable₂ evenSubword :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂).to₂

private lemma computable_oddSubword : Computable₂ oddSubword :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        Computable.snd))).to₂).to₂

private lemma evenSubword_prefix {u v : List ℕ} (huv : u <+: v) {k : ℕ}
    (hk : 2 * k ≤ u.length) : evenSubword v k = evenSubword u k := by
  rcases huv with ⟨t, rfl⟩
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * j < u.length)]

private lemma oddSubword_prefix {u v : List ℕ} (huv : u <+: v) {k : ℕ}
    (hk : 2 * k ≤ u.length) : oddSubword v k = oddSubword u k := by
  rcases huv with ⟨t, rfl⟩
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * j + 1 < u.length)]

private lemma evenSubword_prefixWord (pq : ℕ → ℕ) {n k : ℕ} (hk : 2 * k ≤ n) :
    evenSubword (prefixWord pq n) k = prefixWord (fstStream pq) k := by
  refine List.ext_getElem (by simp [evenSubword]) fun j hj₁ _ ↦ ?_
  simp only [evenSubword, List.length_map, List.length_range] at hj₁
  simp only [evenSubword, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j < n) 0]
  simp

private lemma oddSubword_prefixWord (pq : ℕ → ℕ) {n k : ℕ} (hk : 2 * k ≤ n) :
    oddSubword (prefixWord pq n) k = prefixWord (sndStream pq) k := by
  refine List.ext_getElem (by simp [oddSubword]) fun j hj₁ _ ↦ ?_
  simp only [oddSubword, List.length_map, List.length_range] at hj₁
  simp only [oddSubword, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j + 1 < n) 0]
  simp

end Helpers

section RemarkSigma11

/-- Kleene tree-projection normal form for a lightface $\Sigma^1_1$ binary relation on Baire
space: $R(x, y)$ holds iff there exists a stream witness $z \in \mathbb{N}^\mathbb{N}$ whose
initial segments satisfy a computable ternary prefix predicate $P(x\upharpoonright n,
y\upharpoonright n, z\upharpoonright n)$ for all $n \in \mathbb{N}$. -/
def IsLightfaceSigma11Rel (R : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∃ P : List ℕ → List ℕ → List ℕ → Bool,
    Computable (fun u : (List ℕ × List ℕ) × List ℕ ↦ P u.1.1 u.1.2 u.2) ∧
      ∀ x y : ℕ → ℕ, R x y ↔
        ∃ z : ℕ → ℕ, ∀ n : ℕ, P (prefixWord x n) (prefixWord y n) (prefixWord z n) = true

/-- Analytic Baire choice problem
$\boldsymbol{\Sigma}^1_1\text{-}\mathsf{C}_{\mathbb{N}^\mathbb{N}}$: given the $\{0, 1\}$-valued
characteristic stream of an ill-founded tree on $\mathbb{N}^{<\mathbb{N}}$ representing
interleaved pairs $\langle y, z \rangle$, output the first projection $y$ of an infinite path. -/
def sigma11ChoiceBaire : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦
    {y : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      ∃ z : ℕ → ℕ, pairStream y z ∈ baireInfinitePaths (baireTreeOfStream p)}⟩

/-- Input representation of `sigma11ChoiceBaire`. -/
@[simp, grind =] theorem sigma11ChoiceBaire_ρX :
    sigma11ChoiceBaire.ρX = Representation.idBaire := ofBaireMulti_ρX _

/-- Output representation of `sigma11ChoiceBaire`. -/
@[simp, grind =] theorem sigma11ChoiceBaire_ρY :
    sigma11ChoiceBaire.ρY = Representation.idBaire := ofBaireMulti_ρY _

/-- Membership characterization for `sigma11ChoiceBaire.toMultifunction`. -/
@[simp, grind =] theorem mem_sigma11ChoiceBaire_toMultifunction_iff {p y : ℕ → ℕ} :
    y ∈ sigma11ChoiceBaire.toMultifunction p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ IsBaireTree (baireTreeOfStream p) ∧
      ∃ z : ℕ → ℕ, pairStream y z ∈ baireInfinitePaths (baireTreeOfStream p) := by
  simp [sigma11ChoiceBaire]

/-- **Remark 3.6** (`jump.tex:589`, `[BGP21, Fact 2.3(3)]`):
$\boldsymbol{\Sigma}^1_1\text{-}\mathsf{C}_{\mathbb{N}^\mathbb{N}} \equiv_{\mathrm{sW}}
\mathsf{C}_{\mathbb{N}^\mathbb{N}}$. -/
theorem strongWeihrauchEquiv_sigma11ChoiceBaire_choiceBaire :
    StrongWeihrauchEquiv sigma11ChoiceBaire choiceBaire := by
  refine ⟨strong_baire_of_total sigma11ChoiceBaire_ρX sigma11ChoiceBaire_ρY
      choiceBaire_ρX choiceBaire_ρY IsType2Computable.id isType2Computable_fstStream
      fun p ⟨y₀, hy₀⟩ ↦ ?_, ?_⟩
  · obtain ⟨hp, hT, z₀, hyz₀⟩ := mem_sigma11ChoiceBaire_toMultifunction_iff.mp hy₀
    refine ⟨mem_choiceBaire_dom_iff.mpr ⟨hp, hT, pairStream y₀ z₀, hyz₀⟩, fun yz hyz ↦ ?_⟩
    obtain ⟨_, _, hpth⟩ := mem_choiceBaire_toMultifunction_iff.mp hyz
    exact mem_sigma11ChoiceBaire_toMultifunction_iff.mpr
      ⟨hp, hT, sndStream yz, by rwa [pairStream_fstStream_sndStream]⟩
  · let decW : ℕ → List ℕ := Denumerable.ofNat (List ℕ)
    let bound (c : ℕ) : ℕ :=
      let w := decW c
      ((List.range (w.length / 2 + 1)).map fun j ↦ Encodable.encode (evenSubword w j) + 1).foldr
        max 0
    have hdec : Computable decW := (Primrec.ofNat (List ℕ)).to_comp
    have hw_c : Computable fun wc : List ℕ × ℕ ↦ decW wc.2 := hdec.comp Computable.snd
    have hbound : Computable bound :=
      computable_list_foldr computable_nat_max 0 |>.comp
        (Computable.list_map
          (computable_list_range.comp (Computable.succ.comp (Computable.nat_div2.comp
            (Computable.list_length.comp hdec))))
          (Computable.succ.comp (Computable.encode.comp
            (computable_evenSubword.comp (hdec.comp Computable.fst) Computable.snd))).to₂) |>.of_eq
        fun c ↦ by simp [bound, Nat.div2_val]
    let gVal (u : List ℕ) (c : ℕ) : ℕ :=
      let w := decW c
      if (List.range (w.length / 2 + 1)).all
          (fun j ↦ decide (u.getD (Encodable.encode (evenSubword w j)) 0 = 1)) then 1 else 0
    have hgVal : Computable₂ gVal :=
      ((computable_ite_bool
        (computable_list_all
          (computable_list_range.comp (Computable.succ.comp (Computable.nat_div2.comp
            (Computable.list_length.comp hw_c))))
          (computable_eq.comp
            (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
              (Computable.encode.comp
                (computable_evenSubword.comp (hw_c.comp Computable.fst) Computable.snd)))
            (Computable.const 1)).to₂)
        (Computable.const 1) (Computable.const 0)).of_eq
        (g := fun uc : List ℕ × ℕ ↦ gVal uc.1 uc.2) fun ⟨u, c⟩ ↦ by
          dsimp only [gVal]; simp [Nat.div2_val]).to₂
    let Φ (p : ℕ → ℕ) (c : ℕ) : ℕ := gVal (prefixWord p (bound c)) c
    have hle_fold : ∀ (xs : List ℕ) (a : ℕ), a ∈ xs → a ≤ xs.foldr max 0 := by
      intro xs a ha; induction xs with
      | nil => simp at ha
      | cons b bs ih =>
        rcases List.mem_cons.mp ha with rfl | hb
        · exact le_max_left _ _
        · exact (ih hb).trans (le_max_right _ _)
    have hΦ_word : ∀ (p : ℕ → ℕ) (w : List ℕ),
        w ∈ baireTreeOfStream (Φ p) ↔
          ∀ j ≤ w.length / 2, p (Encodable.encode (evenSubword w j)) = 1 := fun p w ↦ by
      rw [mem_baireTreeOfStream_iff]; dsimp only [Φ, gVal, decW]
      rw [Denumerable.ofNat_encode]
      have hall_eq : ((List.range (w.length / 2 + 1)).all fun j ↦
          decide ((prefixWord p (bound (Encodable.encode w))).getD
            (Encodable.encode (evenSubword w j)) 0 = 1)) = true ↔
          ∀ j ≤ w.length / 2, p (Encodable.encode (evenSubword w j)) = 1 := by
        simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
        refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
        have hlt : Encodable.encode (evenSubword w j) < bound (Encodable.encode w) := by
          have hm : Encodable.encode (evenSubword w j) + 1 ∈
              (List.range ((decW (Encodable.encode w)).length / 2 + 1)).map
                fun i ↦ Encodable.encode (evenSubword (decW (Encodable.encode w)) i) + 1 := by
            simp only [decW, Denumerable.ofNat_encode, List.mem_map, List.mem_range]
            exact ⟨j, Nat.lt_succ_of_le hj, rfl⟩
          exact Nat.lt_of_succ_le (hle_fold _ _ hm)
        rw [getD_prefixWord p hlt 0]
      split_ifs with hc
      · exact iff_of_true rfl (hall_eq.mp hc)
      · exact iff_of_false not_false fun h ↦ hc (hall_eq.mpr h)
    refine strong_baire_of_total choiceBaire_ρX choiceBaire_ρY
      sigma11ChoiceBaire_ρX sigma11ChoiceBaire_ρY
      (isType2Computable_bounded hbound hgVal fun _ _ ↦ rfl) IsType2Computable.id
      fun p hp ↦ ?_
    obtain ⟨hp_le, hT, y₀, hy₀⟩ := mem_choiceBaire_dom_iff.mp hp
    have hΦ_le : ∀ k : ℕ, Φ p k ≤ 1 := fun k ↦ by dsimp only [Φ, gVal]; split_ifs <;> omega
    have hΦ_tree : IsBaireTree (baireTreeOfStream (Φ p)) :=
      isBaireTree_iff.mpr fun u v huv hv ↦ (hΦ_word p u).mpr fun j hj ↦ by
        rw [← evenSubword_prefix huv (by omega : 2 * j ≤ u.length)]
        exact (hΦ_word p v).mp hv j (hj.trans (Nat.div_le_div_right huv.length_le))
    have hy₀_in : pairStream y₀ (fun _ ↦ 0) ∈ baireInfinitePaths (baireTreeOfStream (Φ p)) :=
      mem_baireInfinitePaths_iff.mpr fun n ↦ (hΦ_word p _).mpr fun j hj ↦ by
        rw [length_prefixWord] at hj
        rw [evenSubword_prefixWord _ (by omega : 2 * j ≤ n), fstStream_pairStream]
        exact mem_baireTreeOfStream_iff.mp (mem_baireInfinitePaths_iff.mp hy₀ j)
    refine ⟨⟨y₀, mem_sigma11ChoiceBaire_toMultifunction_iff.mpr ⟨hΦ_le, hΦ_tree, fun _ ↦ 0,
        hy₀_in⟩⟩, fun y hy ↦ ?_⟩
    obtain ⟨_, _, z, hyz⟩ := mem_sigma11ChoiceBaire_toMultifunction_iff.mp hy
    refine mem_choiceBaire_toMultifunction_iff.mpr
      ⟨hp_le, hT, mem_baireInfinitePaths_iff.mpr fun n ↦ ?_⟩
    have hm := (hΦ_word p (prefixWord (pairStream y z) (2 * n))).mp
      (mem_baireInfinitePaths_iff.mp hyz (2 * n)) n (by rw [length_prefixWord]; omega)
    rwa [evenSubword_prefixWord _ le_rfl, fstStream_pairStream, ← mem_baireTreeOfStream_iff] at hm

/-- **Remark 3.6** (`rem:no_sigma11_def`, `jump.tex:586-595`): every Baire-space problem whose
graph is lightface $\Sigma^1_1$ strongly Weihrauch reduces to `choiceBaire`. -/
theorem strongWeihrauchReducible_of_isLightfaceSigma11Rel {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hrel : IsLightfaceSigma11Rel fun x y ↦ y ∈ g.toMultifunction x) :
    StrongWeihrauchReducible g choiceBaire := by
  obtain ⟨P, hP, hiff⟩ := hrel
  let decW : ℕ → List ℕ := Denumerable.ofNat (List ℕ)
  have hdec : Computable decW := (Primrec.ofNat (List ℕ)).to_comp
  let bound (c : ℕ) : ℕ := (decW c).length / 2
  have hbound : Computable bound :=
    (Computable.nat_div2.comp (Computable.list_length.comp hdec)).of_eq fun c ↦ Nat.div2_val _
  let gVal (wx : List ℕ) (c : ℕ) : ℕ :=
    let w := decW c
    if (List.range (w.length / 2 + 1)).all
        (fun j ↦ P (wx.take j) (evenSubword w j) (oddSubword w j)) then 1 else 0
  have hw_c : Computable fun wc : List ℕ × ℕ ↦ decW wc.2 := hdec.comp Computable.snd
  have hgVal : Computable₂ gVal :=
    ((computable_ite_bool
      (computable_list_all
        (computable_list_range.comp (Computable.succ.comp (Computable.nat_div2.comp
          (Computable.list_length.comp hw_c))))
        (hP.comp
          (((computable_list_take.comp Computable.snd
              (Computable.fst.comp Computable.fst)).pair
            (computable_evenSubword.comp (hw_c.comp Computable.fst) Computable.snd)).pair
            (computable_oddSubword.comp (hw_c.comp Computable.fst) Computable.snd))).to₂)
      (Computable.const 1) (Computable.const 0)).of_eq
      (g := fun uc : List ℕ × ℕ ↦ gVal uc.1 uc.2) fun ⟨wx, c⟩ ↦ by
        dsimp only [gVal]; simp [Nat.div2_val]).to₂
  let Φ (x : ℕ → ℕ) (c : ℕ) : ℕ := gVal (prefixWord x (bound c)) c
  have hΦ_word : ∀ (x : ℕ → ℕ) (w : List ℕ),
      w ∈ baireTreeOfStream (Φ x) ↔
        ∀ j ≤ w.length / 2, P (prefixWord x j) (evenSubword w j) (oddSubword w j) = true :=
    fun x w ↦ by
      rw [mem_baireTreeOfStream_iff]; dsimp only [Φ, gVal, bound, decW]
      rw [Denumerable.ofNat_encode]
      have hall_eq : ((List.range (w.length / 2 + 1)).all fun j ↦
          P ((prefixWord x (w.length / 2)).take j) (evenSubword w j) (oddSubword w j)) = true ↔
          ∀ j ≤ w.length / 2, P (prefixWord x j) (evenSubword w j) (oddSubword w j) = true := by
        simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff]
        exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [take_prefixWord_of_le x hj]
      split_ifs with hc
      · exact iff_of_true rfl (hall_eq.mp hc)
      · exact iff_of_false not_false fun h ↦ hc (hall_eq.mpr h)
  refine (strong_baire_of_total hgX hgY sigma11ChoiceBaire_ρX sigma11ChoiceBaire_ρY
    (isType2Computable_bounded hbound hgVal fun _ _ ↦ rfl) IsType2Computable.id
    fun x ⟨y₀, hy₀⟩ ↦ ?_).trans strongWeihrauchEquiv_sigma11ChoiceBaire_choiceBaire.1
  obtain ⟨z₀, hz₀⟩ := (hiff x y₀).mp hy₀
  have hΦ_le : ∀ k : ℕ, Φ x k ≤ 1 := fun k ↦ by dsimp only [Φ, gVal]; split_ifs <;> omega
  have hΦ_tree : IsBaireTree (baireTreeOfStream (Φ x)) :=
    isBaireTree_iff.mpr fun u v huv hv ↦ (hΦ_word x u).mpr fun j hj ↦ by
      have hjlen : 2 * j ≤ u.length := by omega
      rw [← evenSubword_prefix huv hjlen, ← oddSubword_prefix huv hjlen]
      exact (hΦ_word x v).mp hv j (hj.trans (Nat.div_le_div_right huv.length_le))
  have hyz₀_in : pairStream y₀ z₀ ∈ baireInfinitePaths (baireTreeOfStream (Φ x)) :=
    mem_baireInfinitePaths_iff.mpr fun n ↦ (hΦ_word x _).mpr fun j hj ↦ by
      rw [length_prefixWord] at hj
      rw [evenSubword_prefixWord _ (by omega : 2 * j ≤ n),
        oddSubword_prefixWord _ (by omega : 2 * j ≤ n),
        fstStream_pairStream, sndStream_pairStream]
      exact hz₀ j
  refine ⟨⟨y₀, mem_sigma11ChoiceBaire_toMultifunction_iff.mpr ⟨hΦ_le, hΦ_tree, z₀, hyz₀_in⟩⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨_, _, z, hyz⟩ := mem_sigma11ChoiceBaire_toMultifunction_iff.mp hy
  refine (hiff x y).mpr ⟨z, fun n ↦ ?_⟩
  have hm := (hΦ_word x (prefixWord (pairStream y z) (2 * n))).mp
    (mem_baireInfinitePaths_iff.mp hyz (2 * n)) n (by rw [length_prefixWord]; omega)
  rwa [evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
    fstStream_pairStream, sndStream_pairStream] at hm

/-- **Remark 3.6** (`rem:no_sigma11_def`, `jump.tex:586-595`): no Baire-space problem `g` with a
lightface $\Sigma^1_1$ graph satisfies $\mathsf{C}_{\mathbb{N}^\mathbb{N}} <_{\mathrm{W}} g$; in
particular, no operator giving a lightface $\Sigma^1_1$ problem at `choiceBaire` can induce a jump
operator on `WeihrauchDegree`. -/
theorem not_weihrauchStrictLt_choiceBaire_of_isLightfaceSigma11Rel {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hrel : IsLightfaceSigma11Rel fun x y ↦ y ∈ g.toMultifunction x) :
    ¬ WeihrauchStrictLt choiceBaire g :=
  fun hlt ↦ hlt.2
    (strongWeihrauchReducible_of_isLightfaceSigma11Rel hgX hgY hrel).weihrauchReducible

end RemarkSigma11

section TheoremJumpCompProd

private def badZeroWitnessWord (wt : List ℕ) : Bool :=
  (List.range wt.length).any fun j ↦
    Option.casesOn wt[4 * j + 1]? false fun a ↦
      Option.casesOn wt[4 * (j + 1) + 1]? false fun b ↦
        !decide (a < b) || Option.casesOn wt[4 * a + 3]? false fun c ↦ !decide (c = 0)

private def abortEvalItem (sub : List ℕ) (k : ℕ) : Option ℕ :=
  bif decide (sub = []) then none
  else
    let wt := sub.tail
    Option.casesOn (wordMachineType2 (sub.getD 0 0) (evenSubword wt (wt.length / 2)))[k]?
      (bif badZeroWitnessWord wt then some 0 else none) some

private def abortEvalStep (W : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range (W.length + 1)).filterMap fun m ↦ abortEvalItem (W.take m) k).head?

private lemma computable_abortEvalStep : Computable₂ abortEvalStep := by
  have hbad : Computable badZeroWitnessWord := by
    let p_j : List ℕ × ℕ → ℕ := Prod.snd
    have h4j1 : Computable fun x : List ℕ × ℕ ↦ 4 * p_j x + 1 :=
      Computable.succ.comp (computable_nat_mul.comp (Computable.const 4) Computable.snd)
    have h4j1' : Computable fun x : List ℕ × ℕ ↦ 4 * (p_j x + 1) + 1 :=
      Computable.succ.comp (computable_nat_mul.comp (Computable.const 4)
        (Computable.succ.comp Computable.snd))
    have innerC : Computable₂ fun (xa : (List ℕ × ℕ) × ℕ) (b : ℕ) ↦
        !decide (xa.2 < b) ||
          Option.casesOn xa.1.1[4 * xa.2 + 3]? false fun c ↦ !decide (c = 0) :=
      (computable_or.comp
        (computable_not.comp (computable_nat_lt.comp (Computable.snd.comp Computable.fst)
          Computable.snd))
        (Computable.option_casesOn
          (Computable.list_getElem?.comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (computable_nat_add.comp
              (computable_nat_mul.comp (Computable.const 4) (Computable.snd.comp Computable.fst))
              (Computable.const 3)))
          (Computable.const false)
          (computable_not.comp (computable_eq.comp Computable.snd
            (Computable.const 0))).to₂)).to₂
    exact computable_list_any (computable_list_range.comp Computable.list_length)
      (Computable.option_casesOn (Computable.list_getElem?.comp Computable.fst h4j1)
        (Computable.const false)
        (Computable.option_casesOn
          (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
            (h4j1'.comp Computable.fst))
          (Computable.const false) innerC).to₂).to₂
  have hitem : Computable₂ abortEvalItem := by
    let wtOf : List ℕ × ℕ → List ℕ := fun sk ↦ sk.1.tail
    have hwt : Computable wtOf := computable_list_tail.comp Computable.fst
    have hev : Computable fun sk : List ℕ × ℕ ↦ evenSubword (wtOf sk) ((wtOf sk).length / 2) :=
      (computable_evenSubword.comp hwt
        (Computable.nat_div2.comp (Computable.list_length.comp hwt))).of_eq
        fun sk ↦ by simp [Nat.div2_val]
    have hwm : Computable fun sk : List ℕ × ℕ ↦
        (wordMachineType2 (sk.1.getD 0 0) (evenSubword (wtOf sk) ((wtOf sk).length / 2)))[sk.2]? :=
      Computable.list_getElem?.comp
        (computable_wordMachineType2.comp
          (computable_list_getD0.comp Computable.fst (Computable.const 0)) hev)
        Computable.snd
    exact (Computable.cond (computable_eq.comp Computable.fst (Computable.const ([] : List ℕ)))
      (Computable.const none)
      (Computable.option_casesOn hwm
        (Computable.cond (hbad.comp hwt) (Computable.const (some 0)) (Computable.const none))
        (Computable.option_some.comp Computable.snd).to₂)).to₂
  exact (computable_list_head?.comp
    (computable_list_filterMap
      (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp Computable.fst)))
      (hitem.comp
        (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂)).to₂

private lemma isPrefixConsistent_abortEvalStep : IsPrefixConsistent abortEvalStep :=
  isPrefixConsistent_iff.mpr fun u v huv k b hb ↦
    head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le)
      (fun m hm ↦ by
        rcases huv with ⟨r, rfl⟩
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hm)]) hb

private noncomputable def abortEval : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep abortEvalStep)

private lemma isType2Computable_abortEval : IsType2Computable abortEval :=
  IsType2Computable.of_step computable_abortEvalStep isPrefixConsistent_abortEvalStep
    fun _ _ ↦ isPrefixConsistent_abortEvalStep.mem_evalWordMachine_wordMachineOfStep_iff

private lemma badZeroWitnessWord_eq_false_of_mem_wPi02Pi01
    {pz y₁ u : ℕ → ℕ} (hy₁ : y₁ ∈ wPi02Pi01.toMultifunction u) (t : ℕ) :
    badZeroWitnessWord (prefixWord (pairStream pz (pairStream y₁ u)) t) = false := by
  obtain ⟨hmono, hu0⟩ := mem_wPi02Pi01_toMultifunction_iff.mp hy₁
  rw [Bool.eq_false_iff]; intro htrue
  simp only [badZeroWitnessWord, List.any_eq_true, List.mem_range, length_prefixWord] at htrue
  obtain ⟨j, _, hj⟩ := htrue
  cases ha : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * j + 1]? with
  | none => simp [ha] at hj
  | some a =>
    cases hb : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * (j + 1) + 1]? with
    | none => simp [ha, hb] at hj
    | some b =>
      obtain ⟨hla, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hlb, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      have hja : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * j + 1] = y₁ j := by
        rw [getElem_prefixWord, show 4 * j + 1 = 2 * (2 * j) + 1 by omega,
          pairStream_two_mul_add_one, pairStream_two_mul]
      have hjb : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * (j + 1) + 1] =
          y₁ (j + 1) := by
        rw [getElem_prefixWord, show 4 * (j + 1) + 1 = 2 * (2 * (j + 1)) + 1 by omega,
          pairStream_two_mul_add_one, pairStream_two_mul]
      simp only [ha, hb, hja, hjb, hmono (Nat.lt_succ_self j), decide_true, Bool.not_true,
        Bool.false_or] at hj
      cases hc : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * y₁ j + 3]? with
      | none => simp [hc] at hj
      | some c =>
        obtain ⟨hlc, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        have hjc : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * y₁ j + 3] =
            u (y₁ j) := by
          rw [getElem_prefixWord, show 4 * y₁ j + 3 = 2 * (2 * y₁ j + 1) + 1 by omega,
            pairStream_two_mul_add_one, pairStream_two_mul_add_one]
        simp [hc, hjc, hu0 j] at hj

private lemma exists_badZeroWitnessWord_of_notMem_wPi02Pi01
    {pz y₁ u : ℕ → ℕ} (hnot : y₁ ∉ wPi02Pi01.toMultifunction u) :
    ∃ t : ℕ, badZeroWitnessWord (prefixWord (pairStream pz (pairStream y₁ u)) t) = true := by
  rw [mem_wPi02Pi01_toMultifunction_iff, not_and_or] at hnot
  rcases hnot with hnm | hnu
  · have hex : ∃ j : ℕ, ¬ y₁ j < y₁ (j + 1) := by
      by_contra hall; push Not at hall; exact hnm (strictMono_nat_of_lt_succ hall)
    obtain ⟨j, hj⟩ := hex
    let t := 4 * (j + 1) + 2
    refine ⟨t, ?_⟩
    simp only [badZeroWitnessWord, List.any_eq_true, List.mem_range, length_prefixWord]
    refine ⟨j, by omega, ?_⟩
    have ha : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * j + 1]? = some (y₁ j) := by
      rw [getElem?_prefixWord _ (by omega : 4 * j + 1 < t),
        show 4 * j + 1 = 2 * (2 * j) + 1 by omega, pairStream_two_mul_add_one, pairStream_two_mul]
    have hb : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * (j + 1) + 1]? =
        some (y₁ (j + 1)) := by
      rw [getElem?_prefixWord _ (by omega : 4 * (j + 1) + 1 < t),
        show 4 * (j + 1) + 1 = 2 * (2 * (j + 1)) + 1 by omega,
        pairStream_two_mul_add_one, pairStream_two_mul]
    simp [ha, hb, hj]
  · push Not at hnu; obtain ⟨j, hj⟩ := hnu
    let t := max (4 * (j + 1) + 2) (4 * y₁ j + 4)
    refine ⟨t, ?_⟩
    simp only [badZeroWitnessWord, List.any_eq_true, List.mem_range, length_prefixWord]
    refine ⟨j, by omega, ?_⟩
    have ha : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * j + 1]? = some (y₁ j) := by
      rw [getElem?_prefixWord _ (by omega : 4 * j + 1 < t),
        show 4 * j + 1 = 2 * (2 * j) + 1 by omega, pairStream_two_mul_add_one, pairStream_two_mul]
    have hb : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * (j + 1) + 1]? =
        some (y₁ (j + 1)) := by
      rw [getElem?_prefixWord _ (by omega : 4 * (j + 1) + 1 < t),
        show 4 * (j + 1) + 1 = 2 * (2 * (j + 1)) + 1 by omega,
        pairStream_two_mul_add_one, pairStream_two_mul]
    have hc : (prefixWord (pairStream pz (pairStream y₁ u)) t)[4 * y₁ j + 3]? =
        some (u (y₁ j)) := by
      rw [getElem?_prefixWord _ (by omega : 4 * y₁ j + 3 < t),
        show 4 * y₁ j + 3 = 2 * (2 * y₁ j + 1) + 1 by omega,
        pairStream_two_mul_add_one, pairStream_two_mul_add_one]
    simp [ha, hb, hc, hj]

private lemma abortEval_eq_of_mem_wPi02Pi01 {i : ℕ} {pz y₁ u ans : ℕ → ℕ}
    (hy₁ : y₁ ∈ wPi02Pi01.toMultifunction u) (hans : ans ∈ evalType2 i pz) :
    ans ∈ abortEval (prependTag i (pairStream pz (pairStream y₁ u))) := by
  let s := prependTag i (pairStream pz (pairStream y₁ u))
  have hs_cons : ∀ t : ℕ, prefixWord s (t + 1) =
      i :: prefixWord (pairStream pz (pairStream y₁ u)) t := fun t ↦ by
    simp [s, prefixWord_def, List.ofFn_succ]
  rw [abortEval, isPrefixConsistent_abortEvalStep.mem_evalWordMachine_wordMachineOfStep_iff]
  intro k
  obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans k
  let N := 2 * n₀ + 1
  have hmem : ans k ∈ (List.range ((prefixWord s N).length + 1)).filterMap
      fun m ↦ abortEvalItem ((prefixWord s N).take m) k := by
    refine List.mem_filterMap.mpr ⟨2 * n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
    rw [take_prefixWord_of_le s (le_rfl : N ≤ N), hs_cons (2 * n₀)]
    dsimp only [abortEvalItem]
    simp [length_prefixWord, show 2 * n₀ / 2 = n₀ by omega,
      evenSubword_prefixWord _ le_rfl, fstStream_pairStream, hn₀]
  cases hhead : abortEvalStep (prefixWord s N) k with
  | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
  | some b =>
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
    rw [length_prefixWord] at hm_lt
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt)
    rw [take_prefixWord_of_le s hm_le] at hm_eq
    cases m with
    | zero => simp [prefixWord_zero, abortEvalItem] at hm_eq
    | succ t =>
      rw [hs_cons t] at hm_eq
      dsimp only [abortEvalItem] at hm_eq
      simp only [List.getD_cons_zero, List.tail_cons] at hm_eq
      rw [length_prefixWord, evenSubword_prefixWord _ (by omega : 2 * (t / 2) ≤ t),
        fstStream_pairStream] at hm_eq
      cases hwm : (wordMachineType2 i (prefixWord pz (t / 2)))[k]? with
      | none =>
        simp [hwm, badZeroWitnessWord_eq_false_of_mem_wPi02Pi01 hy₁ t] at hm_eq
      | some v =>
        simp only [hwm] at hm_eq
        have hv_eq : b = v := Option.some.inj hm_eq.symm
        subst hv_eq
        have h1 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_left (t / 2) n₀)) hwm
        have h2 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_right (t / 2) n₀)) hn₀
        exact ⟨N, Option.some.inj (h1.symm.trans h2) ▸ hhead⟩

private lemma abortEval_dom_of_zero_compiler {Z : (ℕ → ℕ) → (ℕ → ℕ)}
    (hZ : ∀ (i : ℕ) (pz : ℕ → ℕ),
      (∃ᶠ r in Filter.atTop, Z (prependTag i pz) r = 0) ↔ (evalType2 i pz).Dom)
    (i : ℕ) (pz y₁ : ℕ → ℕ) :
    (abortEval (prependTag i (pairStream pz (pairStream y₁ (Z (prependTag i pz)))))).Dom := by
  classical
  let u := Z (prependTag i pz)
  let s := prependTag i (pairStream pz (pairStream y₁ u))
  have hs_cons : ∀ t : ℕ, prefixWord s (t + 1) =
      i :: prefixWord (pairStream pz (pairStream y₁ u)) t := fun t ↦ by
    simp [s, prefixWord_def, List.ofFn_succ]
  suffices hall : ∀ k : ℕ, ∃ N b : ℕ, abortEvalStep (prefixWord s N) k = some b by
    choose Nf q hNf using hall
    exact Part.dom_iff_mem.mpr
      ⟨q, isPrefixConsistent_abortEvalStep.mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun k ↦ ⟨Nf k, hNf k⟩⟩
  intro k
  by_cases hwm_ex : ∃ n₀ b₀ : ℕ, (wordMachineType2 i (prefixWord pz n₀))[k]? = some b₀
  · obtain ⟨n₀, b₀, hn₀⟩ := hwm_ex
    let N := 2 * n₀ + 1
    have hmem : b₀ ∈ (List.range ((prefixWord s N).length + 1)).filterMap
        fun m ↦ abortEvalItem ((prefixWord s N).take m) k := by
      refine List.mem_filterMap.mpr ⟨2 * n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
      rw [take_prefixWord_of_le s le_rfl, hs_cons (2 * n₀)]
      dsimp only [abortEvalItem]
      simp [length_prefixWord, show 2 * n₀ / 2 = n₀ by omega,
        evenSubword_prefixWord _ le_rfl, fstStream_pairStream, hn₀]
    cases hhead : abortEvalStep (prefixWord s N) k with
    | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
    | some b => exact ⟨N, b, hhead⟩
  · have hndom : ¬ (evalType2 i pz).Dom := fun hdom ↦ by
      obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans k
      exact hwm_ex ⟨n₀, ans k, hn₀⟩
    have hy₁_not : y₁ ∉ wPi02Pi01.toMultifunction u := fun hy₁ ↦
      hndom ((hZ i pz).mp (mem_wPi02Pi01_dom_iff.mp ⟨y₁, hy₁⟩))
    obtain ⟨t₀, ht₀⟩ := exists_badZeroWitnessWord_of_notMem_wPi02Pi01 (pz := pz) hy₁_not
    let N := t₀ + 1
    have hmem : 0 ∈ (List.range ((prefixWord s N).length + 1)).filterMap
        fun m ↦ abortEvalItem ((prefixWord s N).take m) k := by
      refine List.mem_filterMap.mpr ⟨t₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
      rw [take_prefixWord_of_le s le_rfl, hs_cons t₀]
      dsimp only [abortEvalItem]
      simp only [List.getD_cons_zero, List.tail_cons]
      rw [length_prefixWord, evenSubword_prefixWord _ (by omega : 2 * (t₀ / 2) ≤ t₀),
        fstStream_pairStream]
      cases hwm : (wordMachineType2 i (prefixWord pz (t₀ / 2)))[k]? with
      | some v => exact (hwm_ex ⟨t₀ / 2, v, hwm⟩).elim
      | none => simp [ht₀]
    cases hhead : abortEvalStep (prefixWord s N) k with
    | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
    | some b => exact ⟨N, b, hhead⟩

/-- Totalization preserves associativity of `compProd` up to strong Weihrauch equivalence:
$\mathsf{T}((f * g) * h) \equiv_{\mathrm{sW}} \mathsf{T}(f * (g * h))$. -/
theorem strongWeihrauchEquiv_totalize_compProd_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
    (f : Problem X₁ Y₁) (g : Problem X₂ Y₂) (h : Problem X₃ Y₃) :
    StrongWeihrauchEquiv (totalize (compProd (compProd f g) h))
      (totalize (compProd f (compProd g h))) := by
  refine ⟨?_, ?_⟩
  · let G₁ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pw ↦ (evalCont (fstStream pw) (sndStream pw)).map sndStream
    obtain ⟨γ₁, hcγ₁, hγ₁⟩ := exists_isType2Computable_evalCont_curry
      (isType2Computable_map_some isType2Computable_sndStream isType2Computable_evalCont_pair)
    let G₂ : (ℕ → ℕ) →. (ℕ → ℕ) := fun p_vw ↦
      ((evalCont (fstStream p_vw) (sndStream (sndStream p_vw))).map fun qy ↦
        pairStream qy (sndStream p_vw)).bind fun qy_vw ↦
          evalCont (fstStream (fstStream qy_vw)) (fstStream (sndStream qy_vw))
    have hcG₂ : IsType2Computable G₂ :=
      (isType2Computable_evalCont_of_some
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)).comp
        (isType2Computable_pair_some_right
          (isType2Computable_evalCont_of_some isType2Computable_fstStream
            (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
          isType2Computable_sndStream)
    obtain ⟨γ₂, hcγ₂, hγ₂⟩ := exists_isType2Computable_evalCont_curry hcG₂
    let Φ₁ (px : ℕ → ℕ) : ℕ → ℕ :=
      pairStream (γ₂ (fstStream px)) (pairStream (γ₁ (fstStream px)) (sndStream px))
    let Ψ₁ (u₁_vw : ℕ → ℕ) : ℕ → ℕ :=
      pairStream (pairStream (fstStream u₁_vw) (fstStream (sndStream u₁_vw)))
        (sndStream (sndStream u₁_vw))
    refine strongWeihrauchReducible_totalize_of_total_baire (compProd_ρX _ _) (compProd_ρY _ _)
      (compProd_ρX _ _) (compProd_ρY _ _)
      (isType2Computable_some_pair (isType2Computable_some_comp hcγ₂ isType2Computable_fstStream)
        (isType2Computable_some_pair
          (isType2Computable_some_comp hcγ₁ isType2Computable_fstStream)
          isType2Computable_sndStream))
      (isType2Computable_some_pair
        (isType2Computable_some_pair isType2Computable_fstStream
          (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream))
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
      fun px hdom ↦ ?_
    rw [compProd_dom] at hdom; obtain ⟨hxh, hall⟩ := hdom
    have hX_dom : pairStream (γ₁ (fstStream px)) (sndStream px) ∈ (compProd g h).dom := by
      rw [compProd_dom]
      refine ⟨by simpa using hxh, fun w hw ↦ ?_⟩
      simp only [sndStream_pairStream, fstStream_pairStream] at hw ⊢
      obtain ⟨qy, hqy_ev, hqy_dom⟩ := hall w hw
      have hqy_r : qy ∈ (compProd f g).dom := by
        simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hqy_dom
      rw [compProd_dom] at hqy_r
      exact ⟨sndStream qy, by
        rw [hγ₁]; exact (Part.mem_map_iff _).mpr ⟨qy, by simpa [G₁] using hqy_ev, rfl⟩, hqy_r.1⟩
    refine ⟨by
        rw [compProd_dom]
        refine ⟨by simpa [Φ₁, ← toBaire_toMultifunction_dom, ← Problem.dom_eq] using hX_dom,
          fun vw hvw ↦ ?_⟩
        simp only [sndStream_pairStream, fstStream_pairStream, toBaire_compProd,
          mem_compProd_toMultifunction_iff] at hvw ⊢
        obtain ⟨_, _, hw, y, hy_ev, hv⟩ := hvw
        obtain ⟨qy, hqy_ev, hqy_dom⟩ := hall (sndStream vw) hw
        have hqy_r : qy ∈ (compProd f g).dom := by
          simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hqy_dom
        rw [compProd_dom] at hqy_r; rw [hγ₁] at hy_ev
        obtain ⟨qy', hqy'_ev, hy_eq⟩ := (Part.mem_map_iff _).mp hy_ev
        simp only [fstStream_pairStream, sndStream_pairStream] at hqy'_ev
        obtain rfl : qy' = qy := Part.mem_unique hqy'_ev hqy_ev; subst hy_eq
        obtain ⟨z, hz_ev, hzf⟩ := hqy_r.2 (fstStream vw) hv
        exact ⟨z, by rw [hγ₂]; exact Part.mem_bind_iff.mpr ⟨pairStream qy' vw,
          (Part.mem_map_iff _).mpr ⟨qy', by simpa using hqy_ev, by rw [sndStream_pairStream]⟩,
          by simpa using hz_ev⟩, hzf⟩,
      fun u₁_vw hu₁_vw ↦ ?_⟩
    simp only [mem_compProd_toMultifunction_iff, toBaire_compProd, fstStream_pairStream,
      sndStream_pairStream] at hu₁_vw
    obtain ⟨_, _, ⟨_, _, hw, y, hy_ev, hv⟩, z, hz_ev, hu₁⟩ := hu₁_vw
    obtain ⟨qy, hqy_ev, hqy_dom⟩ := hall (sndStream (sndStream u₁_vw)) hw
    rw [hγ₁] at hy_ev; obtain ⟨qy', hqy'_ev, hy_eq⟩ := (Part.mem_map_iff _).mp hy_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hqy'_ev
    obtain rfl : qy' = qy := Part.mem_unique hqy'_ev hqy_ev; subst hy_eq
    rw [hγ₂] at hz_ev; obtain ⟨_, hqy_vw, hz_ev'⟩ := Part.mem_bind_iff.mp hz_ev
    obtain ⟨qy'', hqy''_ev, rfl⟩ := (Part.mem_map_iff _).mp hqy_vw
    obtain rfl : qy'' = qy' := Part.mem_unique (by simpa using hqy''_ev) hqy_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hz_ev'
    have hqy_r : qy'' ∈ (compProd f g).dom := by
      simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hqy_dom
    rw [compProd_dom] at hqy_r
    exact mem_compProd_toMultifunction_iff.mpr ⟨hxh, hall, by simpa [Ψ₁] using hw, qy'',
      by simpa [Ψ₁] using hqy_ev, by
        rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
        exact ⟨hqy_r.1, hqy_r.2, by simpa [Ψ₁] using hv, z, by simpa [Ψ₁] using hz_ev',
          by simpa [Ψ₁] using hu₁⟩⟩
  · let G₃ : (ℕ → ℕ) →. (ℕ → ℕ) := fun pw_v ↦
      evalCont (fstStream (fstStream pw_v))
        (pairStream (sndStream pw_v) (sndStream (fstStream pw_v)))
    obtain ⟨γ₃, hcγ₃, hγ₃⟩ := exists_isType2Computable_evalCont_curry
      (isType2Computable_evalCont_of_some
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
        (isType2Computable_some_pair isType2Computable_sndStream
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream)))
    let G₄ : (ℕ → ℕ) →. (ℕ → ℕ) := fun Ppg_w ↦
      (evalCont (sndStream (fstStream Ppg_w)) (sndStream Ppg_w)).map fun y ↦
        pairStream (γ₃ (pairStream (fstStream (fstStream Ppg_w)) (sndStream Ppg_w))) y
    obtain ⟨γ₄, hcγ₄, hγ₄⟩ := exists_isType2Computable_evalCont_curry
      (isType2Computable_pair_some_left
        (isType2Computable_some_comp hcγ₃ (isType2Computable_some_pair
          (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
          isType2Computable_sndStream))
        (isType2Computable_evalCont_of_some
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream)
          isType2Computable_sndStream))
    let Φ₂ (PX : ℕ → ℕ) : ℕ → ℕ :=
      pairStream (γ₄ (pairStream (fstStream PX) (fstStream (sndStream PX))))
        (sndStream (sndStream PX))
    let Ψ₂ (uv_w : ℕ → ℕ) : ℕ → ℕ :=
      pairStream (fstStream (fstStream uv_w))
        (pairStream (sndStream (fstStream uv_w)) (sndStream uv_w))
    refine strongWeihrauchReducible_totalize_of_total_baire (compProd_ρX _ _) (compProd_ρY _ _)
      (compProd_ρX _ _) (compProd_ρY _ _)
      (isType2Computable_some_pair
        (isType2Computable_some_comp hcγ₄ (isType2Computable_some_pair isType2Computable_fstStream
          (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)))
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_fstStream)
        (isType2Computable_some_pair
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream)
          isType2Computable_sndStream))
      fun PX hdom ↦ ?_
    rw [compProd_dom] at hdom; obtain ⟨hX_rdom, hall⟩ := hdom
    have hX_dom : sndStream PX ∈ (compProd g h).dom := by
      simpa [Problem.dom_eq, compProd_toMultifunction_dom] using hX_rdom
    rw [compProd_dom] at hX_dom; obtain ⟨hxh, hall_g⟩ := hX_dom
    refine ⟨by
        rw [compProd_dom]
        refine ⟨by simpa [Φ₂] using hxh, fun w hw ↦ ?_⟩
        simp only [sndStream_pairStream, fstStream_pairStream] at hw ⊢
        obtain ⟨y, hy_ev, hyg⟩ := hall_g w hw
        let q := γ₃ (pairStream (fstStream PX) w)
        have hqy_dom : pairStream q y ∈ (compProd f g).dom := by
          rw [compProd_dom]; refine ⟨by simpa using hyg, fun v hv ↦ ?_⟩
          simp only [sndStream_pairStream, fstStream_pairStream] at hv ⊢
          obtain ⟨z, hz_ev, hzf⟩ := hall (pairStream v w) (by
            rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
            exact ⟨hxh, hall_g, by simpa using hw, y, by simpa using hy_ev, by simpa using hv⟩)
          exact ⟨z, by dsimp only [q]; rw [hγ₃]; simpa [G₃] using hz_ev, hzf⟩
        exact ⟨pairStream q y, by
          rw [hγ₄]; exact (Part.mem_map_iff _).mpr ⟨y, by simpa using hy_ev, by simp [q]⟩,
          by rwa [← toBaire_toMultifunction_dom, toBaire_compProd, ← Problem.dom_eq]⟩,
      fun uv_w huv_w ↦ ?_⟩
    simp only [mem_compProd_toMultifunction_iff, toBaire_compProd, fstStream_pairStream,
      sndStream_pairStream] at huv_w
    obtain ⟨_, _, hw, qy, hqy_ev, _, _, hv, z, hz_ev, hu⟩ := huv_w
    rw [hγ₄] at hqy_ev; obtain ⟨y, hy_ev, rfl⟩ := (Part.mem_map_iff _).mp hqy_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hy_ev hv hz_ev
    rw [hγ₃] at hz_ev
    simp only [fstStream_pairStream, sndStream_pairStream] at hz_ev
    refine mem_compProd_toMultifunction_iff.mpr ⟨hX_rdom, hall, ?_, z, ?_, ?_⟩
    · rw [toBaire_compProd, mem_compProd_toMultifunction_iff]
      exact ⟨hxh, hall_g, by simpa [Ψ₂] using hw, y, by simpa [Ψ₂] using hy_ev,
        by simpa [Ψ₂] using hv⟩
    · simpa [Ψ₂] using hz_ev
    · simpa [Ψ₂] using hu

/-- **Theorem 3.10** (`thm:jump=w*f*w`, `jump.tex:695-741`, right-associated parenthesization):
$\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}(\mathsf{W} * (f * \mathsf{W}))$. -/
theorem weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_right {X Y : Type*}
    (f : Problem X Y) :
    WeihrauchEquiv (totJump f) (totalize (compProd wPi02Pi01 (compProd f wPi02Pi01))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, hZ_comp, _, hZ_iff⟩ := exists_isType2Computable_dom_evalType2_iff
    have ht_comp : IsType2Computable
        (fun x : ℕ → ℕ ↦ Part.some (Z (prependTag (x 0) (tailStream (tailStream x))))) :=
      isType2Computable_some_comp hZ_comp (isType2Computable_prependTag_coord 0
        isType2Computable_tail2)
    obtain ⟨vMap, hv_comp, hv_spec⟩ := exists_isType2Computable_evalCont_curry
      (isType2Computable_comp_some _ (isType2Computable_evalType2_coord 0 isType2Computable_tail2)
        isType2Computable_fstStream)
    have hu_pair : IsType2Computable (fun x_y23 : ℕ → ℕ ↦ Part.some
        (Z (prependTag (fstStream x_y23 1)
          (pairStream (tailStream (tailStream (fstStream x_y23)))
            (fstStream (sndStream x_y23)))))) := by
      have hpz := isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_tail2 isType2Computable_fstStream)
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)
      have htag := isType2Computable_prependTag_coord 2 hpz
      have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (p 2)
            (pairStream (tailStream (tailStream (fstStream p))) (fstStream (sndStream p))))) =
          fun p : ℕ → ℕ ↦ Part.some (prependTag (fstStream p 1)
            (pairStream (tailStream (tailStream (fstStream p))) (fstStream (sndStream p)))) :=
        funext fun p ↦ by rw [fstStream_apply]
      exact isType2Computable_some_comp hZ_comp (heq ▸ htag)
    obtain ⟨wMap, hw_comp, hw_spec⟩ := exists_isType2Computable_evalCont_curry hu_pair
    let tMap (x : ℕ → ℕ) : ℕ → ℕ := Z (prependTag (x 0) (tailStream (tailStream x)))
    let Φ (x : ℕ → ℕ) : ℕ → ℕ := pairStream (wMap x) (pairStream (vMap x) (tMap x))
    have hcΦ : IsType2Computable (fun x ↦ Part.some (Φ x)) :=
      isType2Computable_some_pair hw_comp (isType2Computable_some_pair hv_comp ht_comp)
    let bundle (xy : ℕ → ℕ) : ℕ → ℕ :=
      let x := fstStream xy; let out := sndStream xy
      let y₁ := fstStream out; let y₂ := fstStream (sndStream out)
      let pz := pairStream (tailStream (tailStream x)) y₂
      prependTag (x 1) (pairStream pz (pairStream y₁ (Z (prependTag (x 1) pz))))
    have hc_bundle : IsType2Computable (fun xy ↦ Part.some (bundle xy)) := by
      have hpz := isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_tail2 isType2Computable_fstStream)
        (isType2Computable_some_comp isType2Computable_fstStream
          (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream))
      have hi_pz : IsType2Computable (fun xy : ℕ → ℕ ↦ Part.some
          (prependTag (fstStream xy 1)
            (pairStream (tailStream (tailStream (fstStream xy)))
              (fstStream (sndStream (sndStream xy)))))) := by
        have htag := isType2Computable_prependTag_coord 2 hpz
        have heq : (fun xy : ℕ → ℕ ↦ Part.some (prependTag (xy 2)
              (pairStream (tailStream (tailStream (fstStream xy)))
                (fstStream (sndStream (sndStream xy)))))) =
            fun xy : ℕ → ℕ ↦ Part.some (prependTag (fstStream xy 1)
              (pairStream (tailStream (tailStream (fstStream xy)))
                (fstStream (sndStream (sndStream xy))))) :=
          funext fun xy ↦ by rw [fstStream_apply]
        exact heq ▸ htag
      have hu := isType2Computable_some_comp hZ_comp hi_pz
      have hy₁ := isType2Computable_some_comp isType2Computable_fstStream
        isType2Computable_sndStream
      have hbody := isType2Computable_some_pair hpz (isType2Computable_some_pair hy₁ hu)
      have htag := isType2Computable_prependTag_coord 2 hbody
      have heq : (fun xy : ℕ → ℕ ↦ Part.some (prependTag (xy 2)
            (pairStream (pairStream (tailStream (tailStream (fstStream xy)))
              (fstStream (sndStream (sndStream xy))))
              (pairStream (fstStream (sndStream xy))
                (Z (prependTag (fstStream xy 1)
                  (pairStream (tailStream (tailStream (fstStream xy)))
                    (fstStream (sndStream (sndStream xy)))))))))) =
          fun xy : ℕ → ℕ ↦ Part.some (bundle xy) :=
        funext fun xy ↦ by dsimp only [bundle]; rw [fstStream_apply]
      exact heq ▸ htag
    let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := fun xy ↦ abortEval (bundle xy)
    refine (weihrauchReducible_baire_iff (totJump_ρX f) (totJump_ρY f)
      (by simp) (by simp)).mpr ⟨fun x ↦ Part.some (Φ x), Ψ, hcΦ,
        isType2Computable_comp_some _ isType2Computable_abortEval hc_bundle,
        fun x _ ↦ ⟨Φ x, Part.mem_some _, by simp, fun out hout ↦ ?_⟩⟩
    let e := x 0; let i := x 1; let p := tailStream (tailStream x)
    let y₁ := fstStream out; let y₂ := fstStream (sndStream out)
    have hdomΨ : (Ψ (pairStream x out)).Dom := by
      dsimp only [Ψ, bundle]; rw [fstStream_pairStream, sndStream_pairStream]
      exact abortEval_dom_of_zero_compiler hZ_iff i (pairStream p y₂) y₁
    classical
    by_cases hval : totJumpValid f e i p
    · obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
      have ht_dom : tMap x ∈ wPi02Pi01.dom :=
        mem_wPi02Pi01_dom_iff.mpr ((hZ_iff e p).mpr (Part.dom_iff_mem.mpr ⟨r, hr⟩))
      have hvt_dom : pairStream (vMap x) (tMap x) ∈ (compProd f wPi02Pi01).dom := by
        rw [compProd_dom]
        refine ⟨?_, fun y₃ _ ↦ ?_⟩
        · rw [sndStream_pairStream, ← toBaire_toMultifunction_dom, toBaire_wPi02Pi01,
            ← Problem.dom_eq]
          exact ht_dom
        · simp only [fstStream_pairStream]
          refine ⟨r, ?_, by rwa [← toBaire_toMultifunction_dom, ← Problem.dom_eq]⟩
          rw [hv_spec, fstStream_pairStream]; exact hr
      have hΦ_dom : Φ x ∈ (compProd wPi02Pi01 (compProd f wPi02Pi01)).dom := by
        rw [compProd_dom]
        refine ⟨by simpa [Φ, ← toBaire_toMultifunction_dom, ← Problem.dom_eq] using hvt_dom,
          fun y23 hy23 ↦ ?_⟩
        simp only [Φ, sndStream_pairStream, fstStream_pairStream, toBaire_compProd,
          mem_compProd_toMultifunction_iff] at hy23 ⊢
        obtain ⟨_, _, _, r', hr', hy2_mem⟩ := hy23
        rw [hv_spec, fstStream_pairStream] at hr'
        have hr_eq : r' = r := Part.mem_unique hr' hr
        have hi_dom := hdom_i r hr (fstStream y23) (hr_eq ▸ hy2_mem)
        refine ⟨Z (prependTag i (pairStream p (fstStream y23))), ?_, ?_⟩
        · rw [hw_spec, fstStream_pairStream, sndStream_pairStream]; exact Part.mem_some _
        · rw [← toBaire_toMultifunction_dom, toBaire_wPi02Pi01, ← Problem.dom_eq,
            mem_wPi02Pi01_dom_iff]
          exact (hZ_iff i (pairStream p (fstStream y23))).mpr hi_dom
      have hout_mem := mem_totalize_toMultifunction_iff.mp hout hΦ_dom
      simp only [Φ, mem_compProd_toMultifunction_iff, toBaire_compProd, fstStream_pairStream,
        sndStream_pairStream, toBaire_wPi02Pi01] at hout_mem
      obtain ⟨_, _, ⟨_, _, _, r', hr', hy₂_f⟩, u', hu'_ev, hy₁_w⟩ := hout_mem
      rw [hv_spec, fstStream_pairStream] at hr'
      have hr_eq : r' = r := Part.mem_unique hr' hr
      rw [hw_spec, fstStream_pairStream, sndStream_pairStream, Part.mem_some_iff] at hu'_ev
      subst hu'_ev
      have hy₂_f' : y₂ ∈ f.toBaire.toMultifunction r := hr_eq ▸ hy₂_f
      obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp (hdom_i r hr y₂ hy₂_f')
      refine ⟨ans, ?_, mem_totJump_toMultifunction_iff.mpr fun _ ↦ ⟨r, hr, y₂, hy₂_f', hans⟩⟩
      dsimp only [Ψ, bundle]; rw [fstStream_pairStream, sndStream_pairStream]
      exact abortEval_eq_of_mem_wPi02Pi01 hy₁_w hans
    · obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdomΨ
      exact ⟨ans, hans, mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hval hv).elim⟩
  · have hcomp_le : WeihrauchReducible (compProd wPi02Pi01 (compProd f wPi02Pi01)) f :=
      (weihrauchReducible_compProd weihrauchReducible_wPi02Pi01_idBaire
        ((weihrauchReducible_compProd (WeihrauchReducible.refl f)
          weihrauchReducible_wPi02Pi01_idBaire).trans
          (weihrauchEquiv_compProd_idBaire_right f).1)).trans
        (weihrauchEquiv_compProd_idBaire_left f).1
    exact weihrauchReducible_totalize_totJump_of_weihrauchReducible
      (compProd_ρX _ _) (compProd_ρY _ _) hcomp_le

/-- **Theorem 3.10** (`thm:jump=w*f*w`, `jump.tex:695-741`, left-associated parenthesization):
$\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}((\mathsf{W} * f) * \mathsf{W})$. -/
theorem weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_left {X Y : Type*}
    (f : Problem X Y) :
    WeihrauchEquiv (totJump f) (totalize (compProd (compProd wPi02Pi01 f) wPi02Pi01)) :=
  (weihrauchEquiv_totJump_totalize_compProd_wPi02Pi01_right f).trans
    (strongWeihrauchEquiv_totalize_compProd_assoc wPi02Pi01 f wPi02Pi01).symm.weihrauchEquiv

end TheoremJumpCompProd

section TheoremTotJumpTotalization

/-- **Corollary 3.13** (`thm:jump=tot`, `jump.tex:878-886`): if total Type-2 computable forward and
backward functionals `Φ, Ψ` uniformly simulate every valid `(e, i, p)` instance of `totJump f` by a
single call to `f`, then $\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}f$. -/
theorem weihrauchEquiv_totJump_totalize_of_total_simulation
    {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    {Φ Ψ : (ℕ → ℕ) → (ℕ → ℕ)}
    (hΦ : IsType2Computable (fun x ↦ Part.some (Φ x)))
    (hΨ : IsType2Computable (fun xq ↦ Part.some (Ψ xq)))
    (hsim : ∀ (e i : ℕ) (p : ℕ → ℕ), totJumpValid f e i p →
      let x := prependTag e (prependTag i p)
      Φ x ∈ f.dom ∧
        ∀ q ∈ f.toMultifunction (Φ x),
          ∃ r ∈ evalType2 e p, ∃ q' ∈ f.toMultifunction r,
            Ψ (pairStream x q) ∈ evalType2 i (pairStream p q')) :
    WeihrauchEquiv (totJump f) (totalize f) := by
  have htb : f.toBaire = f := toBaire_eq_self hfX hfY
  refine ⟨(weihrauchReducible_baire_iff (totJump_ρX f) (totJump_ρY f)
      (by simp [hfX]) (by simp [hfY])).mpr
      ⟨fun x ↦ Part.some (Φ x), fun xq ↦ Part.some (Ψ xq), hΦ, hΨ,
        fun x _ ↦ ⟨Φ x, Part.mem_some _, by simp, fun q hq ↦ ?_⟩⟩,
    weihrauchReducible_totalize_totJump_of_weihrauchReducible hfX hfY (WeihrauchReducible.refl f)⟩
  have hx_eq : prependTag (x 0) (prependTag (x 1) (tailStream (tailStream x))) = x := by
    ext (_ | _ | n) <;> simp
  refine ⟨Ψ (pairStream x q), Part.mem_some _, mem_totJump_toMultifunction_iff.mpr fun hval ↦ ?_⟩
  obtain ⟨hdom_x, hsub_x⟩ := hsim (x 0) (x 1) (tailStream (tailStream x)) hval
  rw [hx_eq] at hdom_x hsub_x
  obtain ⟨r, hr, q', hq', hΨ_mem⟩ := hsub_x q (mem_totalize_toMultifunction_iff.mp hq hdom_x)
  exact ⟨r, hr, q', htb.symm ▸ hq', hΨ_mem⟩

/-- **Theorem 3.12** (`thm:totjump=totalization`, `jump.tex:836-870`): if computable index maps
`φ, ψ : ℕ × ℕ → ℕ` always produce total Type-2 computable functionals and turn any `(e, i)`
Weihrauch reduction to `f` into a reduction via `(φ(e, i), ψ(e, i))`, then
$\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}f$. -/
theorem weihrauchEquiv_totJump_totalize_of_index_maps
    {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    {φ ψ : ℕ × ℕ → ℕ} (hφ : Computable φ) (hψ : Computable ψ)
    (htot_φ : ∀ (e i : ℕ) (p : ℕ → ℕ), (evalType2 (φ (e, i)) p).Dom)
    (htot_ψ : ∀ (e i : ℕ) (pq : ℕ → ℕ), (evalType2 (ψ (e, i)) pq).Dom)
    (hred : ∀ (g : Problem (ℕ → ℕ) (ℕ → ℕ)) (e i : ℕ),
      g.ρX = Representation.idBaire → g.ρY = Representation.idBaire →
      (∀ p ∈ g.dom, ∃ r ∈ evalType2 e p, r ∈ f.dom ∧
        ∀ q ∈ f.toMultifunction r, ∃ t ∈ evalType2 i (pairStream p q), t ∈ g.toMultifunction p) →
      (∀ p ∈ g.dom, ∃ r ∈ evalType2 (φ (e, i)) p, r ∈ f.dom ∧
        ∀ q ∈ f.toMultifunction r,
          ∃ t ∈ evalType2 (ψ (e, i)) (pairStream p q), t ∈ g.toMultifunction p)) :
    WeihrauchEquiv (totJump f) (totalize f) := by
  have htb : f.toBaire = f := toBaire_eq_self hfX hfY
  let Φ (x : ℕ → ℕ) : ℕ → ℕ :=
    (evalType2 (φ (x 0, x 1)) (tailStream (tailStream x))).get (htot_φ _ _ _)
  let Ψ (xq : ℕ → ℕ) : ℕ → ℕ :=
    let x := fstStream xq
    (evalType2 (ψ (x 0, x 1)) (pairStream (tailStream (tailStream x)) (sndStream xq))).get
      (htot_ψ _ _ _)
  have hcΦ_part : IsType2Computable
      (fun x : ℕ → ℕ ↦ evalType2 (φ (x 0, x 1)) (tailStream (tailStream x))) := by
    have htag : IsType2Computable (fun x : ℕ → ℕ ↦
        Part.some (prependTag (φ (x 0, x 1)) (tailStream (tailStream x)))) := by
      let gStep (w : List ℕ) (k : ℕ) : ℕ :=
        if k = 0 then φ (w.getD 0 0, w.getD 1 0) else w.getD (k + 1) 0
      have hgStep : Computable₂ gStep :=
        (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
          (hφ.comp ((computable_list_getD0.comp Computable.fst (Computable.const 0)).pair
            (computable_list_getD0.comp Computable.fst (Computable.const 1))))
          (computable_list_getD0.comp Computable.fst (Computable.succ.comp Computable.snd))).to₂
      refine isType2Computable_bounded
        (computable_nat_add.comp Computable.id (Computable.const 2)) hgStep fun x k ↦ ?_
      cases k with
      | zero =>
        dsimp only [gStep, id]
        simp only [↓reduceIte, getD_prefixWord x (by omega : 0 < 2) 0,
          getD_prefixWord x (by omega : 1 < 2) 0, prependTag_zero]
      | succ m =>
        dsimp only [gStep, id]
        simp only [Nat.add_one_ne_zero, ↓reduceIte,
          getD_prefixWord x (by omega : m + 1 + 1 < m + 1 + 2) 0,
          prependTag_succ, tailStream_apply]
    have hut : IsType2Computable (fun u : ℕ → ℕ ↦ evalType2 (u 0) (tailStream u)) :=
      (funext univType2_def : univType2 = fun u : ℕ → ℕ ↦ evalType2 (u 0) (tailStream u)) ▸
        isType2Computable_univType2
    simpa only [prependTag_zero, tailStream_prependTag] using
      isType2Computable_comp_some _ hut htag
  have hcΦ : IsType2Computable (fun x ↦ Part.some (Φ x)) := by
    have heq : (fun x ↦ evalType2 (φ (x 0, x 1)) (tailStream (tailStream x))) =
        fun x ↦ Part.some (Φ x) :=
      funext fun x ↦ Part.eq_some_iff.mpr (Part.get_mem (htot_φ _ _ _))
    exact heq ▸ hcΦ_part
  have hcΨ_part : IsType2Computable (fun xq : ℕ → ℕ ↦
      evalType2 (ψ (fstStream xq 0, fstStream xq 1))
        (pairStream (tailStream (tailStream (fstStream xq))) (sndStream xq))) := by
    have htag : IsType2Computable (fun xq : ℕ → ℕ ↦ Part.some
        (prependTag (ψ (fstStream xq 0, fstStream xq 1))
          (pairStream (tailStream (tailStream (fstStream xq))) (sndStream xq)))) := by
      let gStep (w : List ℕ) (k : ℕ) : ℕ :=
        if k = 0 then ψ (w.getD 0 0, w.getD 2 0)
        else if (k - 1) % 2 = 0 then w.getD (2 * ((k - 1) / 2 + 2)) 0
        else w.getD (2 * ((k - 1) / 2) + 1) 0
      have hk1 : Computable fun wk : List ℕ × ℕ ↦ wk.2 - 1 :=
        Computable.pred.comp Computable.snd
      have hgStep : Computable₂ gStep :=
        (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
          (hψ.comp ((computable_list_getD0.comp Computable.fst (Computable.const 0)).pair
            (computable_list_getD0.comp Computable.fst (Computable.const 2))))
          (computable_ite_prop
            (computable_eq.comp (computable_nat_mod.comp hk1 (Computable.const 2))
              (Computable.const 0))
            (computable_list_getD0.comp Computable.fst
              (computable_nat_mul.comp (Computable.const 2)
                (computable_nat_add.comp (computable_nat_div.comp hk1 (Computable.const 2))
                  (Computable.const 2))))
            (computable_list_getD0.comp Computable.fst
              (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
                (computable_nat_div.comp hk1 (Computable.const 2))))))).to₂
      refine isType2Computable_bounded
        (computable_nat_add.comp (computable_nat_mul.comp (Computable.const 2) Computable.id)
          (Computable.const 5)) hgStep fun xq k ↦ ?_
      cases k with
      | zero =>
        dsimp only [gStep, id]
        simp only [↓reduceIte, getD_prefixWord xq (by omega : 0 < 5) 0,
          getD_prefixWord xq (by omega : 2 < 5) 0, prependTag_zero, fstStream_apply]
      | succ m =>
        dsimp only [gStep, id]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, prependTag_succ]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d := ⟨m / 2, by omega⟩
          simp only [show 2 * d % 2 = 0 by omega, ↓reduceIte, show 2 * d / 2 = d by omega,
            getD_prefixWord xq (by omega : 2 * (d + 2) < 2 * (2 * d + 1) + 5) 0,
            pairStream_two_mul, tailStream_apply, fstStream_apply]
        · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d + 1 := ⟨m / 2, by omega⟩
          simp only [show (2 * d + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
            show (2 * d + 1) / 2 = d by omega,
            getD_prefixWord xq (by omega : 2 * d + 1 < 2 * (2 * d + 1 + 1) + 5) 0,
            pairStream_two_mul_add_one, sndStream_apply]
    have hut : IsType2Computable (fun u : ℕ → ℕ ↦ evalType2 (u 0) (tailStream u)) :=
      (funext univType2_def : univType2 = fun u : ℕ → ℕ ↦ evalType2 (u 0) (tailStream u)) ▸
        isType2Computable_univType2
    simpa only [prependTag_zero, tailStream_prependTag] using
      isType2Computable_comp_some _ hut htag
  have hcΨ : IsType2Computable (fun xq ↦ Part.some (Ψ xq)) := by
    have heq : (fun xq : ℕ → ℕ ↦ evalType2 (ψ (fstStream xq 0, fstStream xq 1))
        (pairStream (tailStream (tailStream (fstStream xq))) (sndStream xq))) =
        fun xq ↦ Part.some (Ψ xq) :=
      funext fun xq ↦ Part.eq_some_iff.mpr (Part.get_mem (htot_ψ _ _ _))
    exact heq ▸ hcΨ_part
  refine weihrauchEquiv_totJump_totalize_of_total_simulation hfX hfY hcΦ hcΨ fun e i p hval ↦ ?_
  obtain ⟨⟨r₀, hr₀, hr₀_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  rw [htb] at hr₀_dom hdom_i
  let g : Problem (ℕ → ℕ) (ℕ → ℕ) := ofBaireMulti ⟨fun p' ↦
    {t : ℕ → ℕ | p' = p ∧ ∃ r ∈ evalType2 e p, ∃ q' ∈ f.toMultifunction r,
      t ∈ evalType2 i (pairStream p q')}⟩
  have hg_red : ∀ p' ∈ g.dom, ∃ r ∈ evalType2 e p', r ∈ f.dom ∧
      ∀ q ∈ f.toMultifunction r, ∃ t ∈ evalType2 i (pairStream p' q),
        t ∈ g.toMultifunction p' := by
    intro p' hp'_dom
    rw [Problem.dom_eq, Multifunction.mem_dom_iff] at hp'_dom
    obtain ⟨t₀, ht₀⟩ := hp'_dom
    simp only [g, ofBaireMulti_toMultifunction, Set.mem_ofPred_eq] at ht₀
    obtain ⟨rfl, _⟩ := ht₀
    refine ⟨r₀, hr₀, hr₀_dom, fun q hq ↦ ?_⟩
    obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom_i r₀ hr₀ q hq)
    refine ⟨t, ht, ?_⟩
    dsimp only [g]; rw [ofBaireMulti_toMultifunction]
    exact ⟨rfl, r₀, hr₀, q, hq, ht⟩
  have hp_g : p ∈ g.dom := by
    obtain ⟨q₀, hq₀⟩ := hr₀_dom
    obtain ⟨t₀, ht₀⟩ := Part.dom_iff_mem.mp (hdom_i r₀ hr₀ q₀ hq₀)
    rw [Problem.dom_eq, Multifunction.mem_dom_iff]
    refine ⟨t₀, ?_⟩
    dsimp only [g]; rw [ofBaireMulti_toMultifunction]
    exact ⟨rfl, r₀, hr₀, q₀, hq₀, ht₀⟩
  obtain ⟨r₁, hr₁, hr₁_dom, hψ_sub⟩ :=
    hred g e i (ofBaireMulti_ρX _) (ofBaireMulti_ρY _) hg_red p hp_g
  have hΦ_eq : Φ (prependTag e (prependTag i p)) = r₁ := by
    dsimp only [Φ]
    simp only [prependTag_zero, prependTag_succ, tailStream_prependTag]
    exact Part.mem_unique (Part.get_mem _) hr₁
  refine ⟨hΦ_eq ▸ hr₁_dom, fun q hq ↦ ?_⟩
  obtain ⟨t, ht_mem, ht_g⟩ := hψ_sub q (hΦ_eq ▸ hq)
  simp only [g, ofBaireMulti_toMultifunction, Set.mem_ofPred_eq] at ht_g
  obtain ⟨-, r, hr, q', hq', ht_i⟩ := ht_g
  have hΨ_eq : Ψ (pairStream (prependTag e (prependTag i p)) q) = t := by
    dsimp only [Ψ]
    simp only [fstStream_pairStream, sndStream_pairStream, prependTag_zero, prependTag_succ,
      tailStream_prependTag]
    exact Part.mem_unique (Part.get_mem _) ht_mem
  exact ⟨r, hr, q', hq', hΨ_eq ▸ ht_i⟩

end TheoremTotJumpTotalization

end Papers.arxiv_2402_13163
