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

public import Papers.arxiv_2402_13163.TotJumpCompProd
public import Papers.arxiv_2402_13163.TotJumpLattice

/-!
# Necessity of Both Factors $\mathsf{W}$ in Theorem 3.10 (Proposition 3.11)

This module proves Proposition 3.11 of Andrews, Lempp, Marcone, Miller, and Valenti,
*A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`) under standard Lean axioms:
there exists a non-empty single-valued Baire-space problem $f$ (`oneSidedCounterexample`) such that
neither $\mathsf{tJ}(f) \le_{\mathrm{W}} \mathsf{T}(\mathsf{W} * f)$ nor
$\mathsf{tJ}(f) \le_{\mathrm{W}} \mathsf{T}(f * \mathsf{W})$ holds, showing that neither factor of
$\mathsf{W}$ can in general be omitted from $\mathsf{tJ}(f) \equiv_{\mathrm{W}}
\mathsf{T}(\mathsf{W} * f * \mathsf{W})$.

## Main declarations

- `Papers.arxiv_2402_13163.domJump`,
  `Papers.arxiv_2402_13163.not_mem_isType2Computable_domJump`:
  domain-totality jump operator on Baire space and its uncomputability relative to its input.
- `Papers.arxiv_2402_13163.oneSidedCounterexample`: explicit singleton-domain problem mapping
  `domJump (fun _ ↦ 0)` to `domJump (domJump (fun _ ↦ 0))`.
- `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_wPi02Pi01_compProd`,
  `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_totalize_compProd_wPi02Pi01`,
  `Papers.arxiv_2402_13163.exists_not_weihrauchReducible_totJump_one_sided_compProd_wPi02Pi01`:
  Proposition 3.11.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 3
  `\label{sec:tot-jump}`, lines 746–829): Proposition 3.11.

## Formalization Notes

- Proof-level note on Proposition 3.11 (`jump.tex:793-803`): in the second half of the paper's
  proof, querying $\emptyset'[|\tau|]$ inside an unbounded existential $\exists \tau \in
  \mathbb{N}^{<\mathbb{N}}$ is $\Sigma^{0,\emptyset'}_1 = \Sigma^0_2$ rather than decidable from
  $\emptyset'$. Using `domJump` (`p ↦ (c ↦ if (evalType2 c p).Dom then 1 else 0)`) with
  $p_1 = \mathrm{domJump}(0^\mathbb{N})$ and $p_2 = \mathrm{domJump}(p_1)$ decides the $\Sigma^0_1$
  next-zero queries directly from $p_2$ and proves the exact verbatim statement of Proposition 3.11
  via a single-coordinate Kleene fixed-point diagonalization.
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

private lemma isType2Computable_prependTag_coord0
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p 0) (g p))) := by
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
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const 0)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p 0) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p 0) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p 0) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private def evenWords (w : List ℕ) : List ℕ :=
  (List.range (w.length / 2)).map fun j ↦ w.getD (2 * j) 0

private def oddWords (w : List ℕ) : List ℕ :=
  (List.range (w.length / 2)).map fun j ↦ w.getD (2 * j + 1) 0

private lemma computable_evenWords : Computable evenWords :=
  Computable.list_map
    (computable_list_range.comp (Computable.nat_div2.comp Computable.list_length))
    (computable_list_getD0.comp Computable.fst
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂ |>.of_eq
    fun w ↦ by simp [evenWords, Nat.div2_val]

private lemma computable_oddWords : Computable oddWords :=
  Computable.list_map
    (computable_list_range.comp (Computable.nat_div2.comp Computable.list_length))
    (computable_list_getD0.comp Computable.fst
      (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd))).to₂
    |>.of_eq fun w ↦ by simp [oddWords, Nat.div2_val]

private lemma isType2Computable_congr {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) (heq : ∀ x, F x = G x) : IsType2Computable G :=
  (funext heq) ▸ hF

private lemma evenWords_prefix {u v : List ℕ} (huv : u <+: v) :
    evenWords u <+: evenWords v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right huv.length_le :
    u.length / 2 ≤ v.length / 2)
  rcases huv with ⟨t, rfl⟩
  have heq : (List.range (u.length / 2)).map (fun j ↦ (u ++ t).getD (2 * j) 0) =
      evenWords u :=
    List.map_congr_left fun j hj ↦ by
      have hj' := List.mem_range.mp hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 2 * j < u.length)]
  dsimp only [evenWords]
  rw [hd, List.range_add, List.map_append, heq]
  exact List.prefix_append _ _

private lemma oddWords_prefix {u v : List ℕ} (huv : u <+: v) :
    oddWords u <+: oddWords v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.div_le_div_right huv.length_le :
    u.length / 2 ≤ v.length / 2)
  rcases huv with ⟨t, rfl⟩
  have heq : (List.range (u.length / 2)).map (fun j ↦ (u ++ t).getD (2 * j + 1) 0) =
      oddWords u :=
    List.map_congr_left fun j hj ↦ by
      have hj' := List.mem_range.mp hj
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 2 * j + 1 < u.length)]
  dsimp only [oddWords]
  rw [hd, List.range_add, List.map_append, heq]
  exact List.prefix_append _ _

private lemma evenWords_prefixWord (pq : ℕ → ℕ) (L : ℕ) :
    evenWords (prefixWord pq (2 * L)) = prefixWord (fstStream pq) L := by
  refine List.ext_getElem (by simp [evenWords]) fun j hj₁ _ ↦ ?_
  simp only [evenWords, List.length_map, List.length_range, length_prefixWord,
    Nat.mul_div_right _ (by omega : 0 < 2)] at hj₁
  simp only [evenWords, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j < 2 * L) 0]
  simp

private lemma oddWords_prefixWord (pq : ℕ → ℕ) (L : ℕ) :
    oddWords (prefixWord pq (2 * L)) = prefixWord (sndStream pq) L := by
  refine List.ext_getElem (by simp [oddWords]) fun j hj₁ _ ↦ ?_
  simp only [oddWords, List.length_map, List.length_range, length_prefixWord,
    Nat.mul_div_right _ (by omega : 0 < 2)] at hj₁
  simp only [oddWords, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j + 1 < 2 * L) 0]
  simp

end Helpers

section DomJump

/-- Domain-totality jump of a Baire-space stream `p`: maps each machine index `c : ℕ` to `1` if
`evalType2 c p` converges to a total stream, and to `0` otherwise. -/
noncomputable def domJump (p : ℕ → ℕ) (c : ℕ) : ℕ :=
  by classical exact if (evalType2 c p).Dom then 1 else 0

@[simp, grind =]
theorem domJump_eq_one_iff {p : ℕ → ℕ} {c : ℕ} :
    domJump p c = 1 ↔ (evalType2 c p).Dom := by
  classical simp [domJump]

@[simp, grind =]
theorem domJump_eq_zero_iff {p : ℕ → ℕ} {c : ℕ} :
    domJump p c = 0 ↔ ¬ (evalType2 c p).Dom := by
  classical simp [domJump]

private def zeroIfCoordZeroStep (w : List ℕ) (_ : ℕ) : Option ℕ :=
  bif decide (w = []) then none
  else bif decide (w[2 * w.getD 0 0 + 1]? = some 0) then some 0 else none

private lemma isPrefixConsistent_zeroIfCoordZeroStep :
    IsPrefixConsistent zeroIfCoordZeroStep := by
  refine isPrefixConsistent_iff.mpr fun u v huv _ b hb ↦ ?_
  cases u with
  | nil => simp [zeroIfCoordZeroStep] at hb
  | cons c u' =>
    rcases huv with ⟨t, rfl⟩
    dsimp only [zeroIfCoordZeroStep] at hb ⊢
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero,
      List.cons_append] at hb ⊢
    cases hget : (c :: u')[2 * c + 1]? with
    | none => rw [hget] at hb; simp at hb
    | some val =>
      rw [hget] at hb
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
      have hv_get : (c :: (u' ++ t))[2 * c + 1]? = some val := by
        have hpre : (c :: u') <+: (c :: (u' ++ t)) := List.cons_prefix_cons.mpr ⟨rfl, ⟨t, rfl⟩⟩
        exact (List.prefix_iff_getElem?.mp hpre (2 * c + 1) hlt).trans
          ((List.getElem?_eq_getElem hlt).symm.trans hget)
      rw [hv_get]; exact hb

private noncomputable def zeroIfCoordZero : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep zeroIfCoordZeroStep)

private lemma isType2Computable_zeroIfCoordZero : IsType2Computable zeroIfCoordZero := by
  have hc_idx : Computable fun wk : List ℕ × ℕ ↦ 2 * wk.1.getD 0 0 + 1 :=
    Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
      (computable_list_getD0.comp Computable.fst (Computable.const 0)))
  have hc_step : Computable₂ zeroIfCoordZeroStep :=
    (Computable.cond (computable_eq.comp Computable.fst (Computable.const ([] : List ℕ)))
      (Computable.const none)
      (Computable.cond
        (computable_eq.comp (Computable.list_getElem?.comp Computable.fst hc_idx)
          (Computable.const (some 0)))
        (Computable.const (some 0)) (Computable.const none))).to₂
  exact IsType2Computable.of_step hc_step isPrefixConsistent_zeroIfCoordZeroStep
    fun _ _ ↦ isPrefixConsistent_zeroIfCoordZeroStep.mem_evalWordMachine_wordMachineOfStep_iff

private lemma zeroIfCoordZero_dom_iff (c : ℕ) (r : ℕ → ℕ) :
    (zeroIfCoordZero (prependTag c (pairStream r (fun _ ↦ 0)))).Dom ↔ r c = 0 := by
  classical
  let s := prependTag c (pairStream r (fun _ ↦ 0))
  have hs_cons : ∀ L : ℕ, prefixWord s (L + 1) = c :: prefixWord (pairStream r (fun _ ↦ 0)) L :=
    fun L ↦ by simp [s, prefixWord_def, List.ofFn_succ]
  refine ⟨fun hdom ↦ ?_, fun hrc ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨N, hN⟩ :=
      (isPrefixConsistent_zeroIfCoordZeroStep.mem_evalWordMachine_wordMachineOfStep_iff.mp hq) 0
    cases N with
    | zero => simp [prefixWord_zero, zeroIfCoordZeroStep] at hN
    | succ L =>
      rw [hs_cons L] at hN; dsimp only [zeroIfCoordZeroStep] at hN
      simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero] at hN
      cases hget : (c :: prefixWord (pairStream r (fun _ ↦ 0)) L)[2 * c + 1]? with
      | none => rw [hget] at hN; simp at hN
      | some val =>
        rw [hget] at hN
        have hlt : 2 * c < L := by
          have hl := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_cons, length_prefixWord] at hl; omega
        have hval : (c :: prefixWord (pairStream r (fun _ ↦ 0)) L)[2 * c + 1]? = some (r c) := by
          rw [List.getElem?_cons_succ, getElem?_prefixWord _ hlt, pairStream_two_mul]
        have hv_eq : val = r c := Option.some.inj (hget.symm.trans hval)
        subst hv_eq
        cases hrc : r c with
        | zero => rfl
        | succ d => rw [hrc] at hN; simp at hN
  · refine Part.dom_iff_mem.mpr ⟨fun _ ↦ 0,
      isPrefixConsistent_zeroIfCoordZeroStep.mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun _ ↦ ⟨2 * c + 2, ?_⟩⟩
    rw [hs_cons (2 * c + 1)]; dsimp only [zeroIfCoordZeroStep]
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero]
    rw [List.getElem?_cons_succ, getElem?_prefixWord _ (Nat.lt_succ_self (2 * c)),
      pairStream_two_mul, hrc]
    rfl

/-- No Type-2 computable partial stream operator can map `p` to `domJump p`. -/
theorem not_mem_isType2Computable_domJump (p : ℕ → ℕ) {G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hG : IsType2Computable G) : domJump p ∉ G p := by
  intro hmem
  let H : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦
    ((G (tailStream x)).map fun r ↦
      prependTag (x 0) (pairStream r (fun _ ↦ 0))).bind zeroIfCoordZero
  have hc_inner : IsType2Computable (fun xr : ℕ → ℕ ↦
      Part.some (prependTag (fstStream xr 0) (pairStream (sndStream xr) (fun _ ↦ 0)))) := by
    have htag := isType2Computable_prependTag_coord0
      (isType2Computable_some_pair isType2Computable_sndStream
        (IsType2Computable.const (Computable.const 0)))
    have heq : (fun xr : ℕ → ℕ ↦ Part.some (prependTag (xr 0)
          (pairStream (sndStream xr) (fun _ ↦ 0)))) =
        fun xr : ℕ → ℕ ↦ Part.some (prependTag (fstStream xr 0)
          (pairStream (sndStream xr) (fun _ ↦ 0))) :=
      funext fun xr ↦ by rw [fstStream_apply, Nat.mul_zero]
    exact heq ▸ htag
  have hc_map : IsType2Computable (fun x : ℕ → ℕ ↦
      (G (tailStream x)).map fun r ↦ prependTag (x 0) (pairStream r (fun _ ↦ 0))) := by
    have hp := hc_inner.comp (IsType2Computable.id.pair
      (isType2Computable_comp_some G hG isType2Computable_tailStream))
    refine isType2Computable_congr hp fun x ↦ Part.ext fun z ↦ ?_
    simp only [PFun.id_apply, Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff, eq_comm]
    refine ⟨fun ⟨a, ⟨_, rfl, r, hr, ha⟩, hz⟩ ↦ ⟨r, hr, ?_⟩,
      fun ⟨r, hr, hz⟩ ↦ ⟨pairStream x r, ⟨x, rfl, r, hr, rfl⟩, ?_⟩⟩
    · subst ha
      simpa only [fstStream_pairStream, sndStream_pairStream,
        show pairStream x r 0 = x 0 from pairStream_two_mul x r 0] using hz
    · simpa only [fstStream_pairStream, sndStream_pairStream,
        show pairStream x r 0 = x 0 from pairStream_two_mul x r 0] using hz
  have hcH : IsType2Computable H := isType2Computable_zeroIfCoordZero.comp hc_map
  obtain ⟨c₀, hc₀⟩ := exists_fixed_point_evalType2
    (F := fun c q ↦ ((G q).map fun r ↦ prependTag c (pairStream r (fun _ ↦ 0))).bind
      zeroIfCoordZero)
    ⟨H, hcH, fun c q ↦ by simp [H]⟩
  have hdom_iff : (evalType2 c₀ p).Dom ↔ ¬ (evalType2 c₀ p).Dom := by
    conv_lhs => rw [hc₀]
    change (((G p).map fun r ↦ prependTag c₀ (pairStream r (fun _ ↦ 0))).bind
        zeroIfCoordZero).Dom ↔ ¬ (evalType2 c₀ p).Dom
    have hG_eq : G p = Part.some (domJump p) := Part.eq_some_iff.mpr hmem
    simp only [hG_eq, Part.map_some]
    rw [Part.bind_some (f := fun x ↦ zeroIfCoordZero x), zeroIfCoordZero_dom_iff,
      domJump_eq_zero_iff]
  exact iff_not_self hdom_iff

/-- `domJump (fun _ ↦ 0)` is not computable. -/
theorem not_computable_domJump_zero : ¬ Computable (domJump (fun _ ↦ 0)) := fun hc ↦
  not_mem_isType2Computable_domJump (fun _ ↦ 0) (IsType2Computable.const hc) (Part.mem_some _)

end DomJump

section OneSidedCounterexample

/-- First non-computable stream $p_1 := \mathrm{domJump}(0^\mathbb{N})$ used in Proposition 3.11. -/
noncomputable def domJumpOne : ℕ → ℕ := domJump (fun _ ↦ 0)

/-- Second relative jump stream $p_2 := \mathrm{domJump}(p_1)$ used in Proposition 3.11. -/
noncomputable def domJumpTwo : ℕ → ℕ := domJump domJumpOne

/-- Singleton-domain problem $f : \{p_1\} \to \{p_2\}$ witnessing Proposition 3.11. -/
noncomputable def oneSidedCounterexample : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun x ↦ {y : ℕ → ℕ | x = domJumpOne ∧ y = domJumpTwo}⟩

@[simp, grind =]
theorem oneSidedCounterexample_ρX :
    oneSidedCounterexample.ρX = Representation.idBaire := ofBaireMulti_ρX _

@[simp, grind =]
theorem oneSidedCounterexample_ρY :
    oneSidedCounterexample.ρY = Representation.idBaire := ofBaireMulti_ρY _

@[simp, grind =]
theorem toBaire_oneSidedCounterexample :
    oneSidedCounterexample.toBaire = oneSidedCounterexample := toBaire_ofBaireMulti _

@[simp, grind =]
theorem mem_oneSidedCounterexample_toMultifunction_iff {x y : ℕ → ℕ} :
    y ∈ oneSidedCounterexample.toMultifunction x ↔ x = domJumpOne ∧ y = domJumpTwo := by
  simp [oneSidedCounterexample]

@[grind =]
theorem mem_oneSidedCounterexample_dom_iff {x : ℕ → ℕ} :
    x ∈ oneSidedCounterexample.dom ↔ x = domJumpOne := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp

@[grind =]
theorem mem_oneSidedCounterexample_realizerDom_iff {x : ℕ → ℕ} :
    x ∈ oneSidedCounterexample.realizerDom ↔ x = domJumpOne := by
  rw [← toBaire_toMultifunction_dom, toBaire_oneSidedCounterexample, ← Problem.dom_eq,
    mem_oneSidedCounterexample_dom_iff]

theorem oneSidedCounterexample_dom_nonempty : oneSidedCounterexample.dom.Nonempty :=
  ⟨domJumpOne, mem_oneSidedCounterexample_dom_iff.mpr rfl⟩

private def firstOnePos1 (w : List ℕ) : Option ℕ :=
  ((List.range w.length).filter fun s ↦ decide (w[s]? = some 1)).head?

private def skipOneStep1 (w : List ℕ) (d : ℕ) : Option ℕ :=
  (firstOnePos1 w).bind fun t ↦ w[t + 1 + d]?

private lemma firstOnePos1_prefix {u v : List ℕ} (huv : u <+: v) {t : ℕ}
    (ht : firstOnePos1 u = some t) : firstOnePos1 v = some t := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le huv.length_le
  have hfc : (List.range u.length).filter (fun s ↦ decide (v[s]? = some 1)) =
      (List.range u.length).filter (fun s ↦ decide (u[s]? = some 1)) :=
    List.filter_congr fun s hs ↦ by
      have hs' := List.mem_range.mp hs
      rcases huv with ⟨q, rfl⟩; rw [List.getElem?_append_left hs']
  dsimp only [firstOnePos1] at ht ⊢
  rw [hr, List.range_add, List.filter_append, hfc]
  cases hfl : (List.range u.length).filter (fun s ↦ decide (u[s]? = some 1)) with
  | nil => simp [hfl] at ht
  | cons a as => simpa [hfl] using ht

private lemma isPrefixConsistent_skipOneStep1 : IsPrefixConsistent skipOneStep1 := by
  refine isPrefixConsistent_iff.mpr fun u v huv d b hb ↦ ?_
  obtain ⟨t, ht, hget⟩ := Option.bind_eq_some_iff.mp hb
  rw [skipOneStep1, firstOnePos1_prefix huv ht, Option.bind_some]
  obtain ⟨hln, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  exact List.prefix_iff_getElem?.mp huv (t + 1 + d) hln

private noncomputable def skipOne1 : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep skipOneStep1)

private lemma isType2Computable_skipOne1 : IsType2Computable skipOne1 := by
  have hc_pos : Computable firstOnePos1 :=
    computable_list_head?.comp
      (computable_list_filter (computable_list_range.comp Computable.list_length)
        (computable_eq.comp (Computable.list_getElem?.comp Computable.fst Computable.snd)
          (Computable.const (some 1))).to₂)
  have hc_step : Computable₂ skipOneStep1 :=
    (Computable.option_bind (hc_pos.comp Computable.fst)
      (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
        (computable_nat_add.comp (Computable.succ.comp Computable.snd)
          (Computable.snd.comp Computable.fst))).to₂).to₂
  exact IsType2Computable.of_step hc_step isPrefixConsistent_skipOneStep1
    fun _ _ ↦ isPrefixConsistent_skipOneStep1.mem_evalWordMachine_wordMachineOfStep_iff

private lemma skipOne1_zerosPad (k : ℕ) (p : ℕ → ℕ) :
    skipOne1 (zerosPad k (prependTag 1 p)) = Part.some p := by
  let y := zerosPad k (prependTag 1 p)
  have hbase : firstOnePos1 (prefixWord y (k + 1)) = some k := by
    have hpre : (List.range k).filter
        (fun s ↦ decide ((prefixWord y (k + 1))[s]? = some 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs; rw [List.mem_range] at hs
      rw [getElem?_prefixWord y (by omega : s < k + 1)]
      simp [y, hs]
    dsimp only [firstOnePos1]
    rw [length_prefixWord, List.range_succ, List.filter_append, hpre, List.nil_append]
    simp only [List.filter_cons, List.filter_nil]
    rw [getElem?_prefixWord y (Nat.lt_succ_self k)]
    simp [y]
  refine Part.ext fun q ↦ ?_
  rw [skipOne1, isPrefixConsistent_skipOneStep1.mem_evalWordMachine_wordMachineOfStep_iff,
    Part.mem_some_iff, funext_iff]
  refine ⟨fun hall d ↦ ?_, fun hq d ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall d
    obtain ⟨t, ht, hget⟩ := Option.bind_eq_some_iff.mp hn
    have h1 := firstOnePos1_prefix ((prefixWord_isPrefix_iff (p := y)).mpr
      (le_max_left n (k + 1))) ht
    have h2 := firstOnePos1_prefix ((prefixWord_isPrefix_iff (p := y)).mpr
      (le_max_right n (k + 1))) hbase
    have htk : t = k := Option.some.inj (h1.symm.trans h2)
    subst t
    obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp hget
    rw [getElem_prefixWord, zerosPad_apply, ite_eq_right_iff.mpr (by omega),
      show k + 1 + d - k = d + 1 by omega, prependTag_succ] at hval
    exact hval.symm
  · let N := k + 1 + d + 1
    refine ⟨N, ?_⟩
    rw [hq d, skipOneStep1,
      firstOnePos1_prefix ((prefixWord_isPrefix_iff (p := y)).mpr (by omega : k + 1 ≤ N)) hbase,
      Option.bind_some, getElem?_prefixWord y (by omega : k + 1 + d < N)]
    simp only [y, zerosPad_apply, show ¬ (k + 1 + d < k) by omega, ↓reduceIte,
      show k + 1 + d - k = d + 1 by omega, prependTag_succ]

/-- **Proposition 3.11, Part 1** (`jump.tex:757-770`):
$\mathsf{tJ}(f) \not\le_{\mathrm{W}} \mathsf{T}(\mathsf{W} * f)$ for
`f = oneSidedCounterexample`. -/
theorem not_weihrauchReducible_totJump_totalize_wPi02Pi01_compProd :
    ¬ WeihrauchReducible (totJump oneSidedCounterexample)
        (totalize (compProd wPi02Pi01 oneSidedCounterexample)) := by
  intro hred
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
    (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
      (by rw [totalize_ρX, compProd_ρX]) (by rw [totalize_ρY, compProd_ρY])).mp hred
  obtain ⟨e, he⟩ := exists_evalType2_eq isType2Computable_skipOne1
  obtain ⟨i, hi⟩ := exists_evalType2_eq isType2Computable_sndStream
  let x₀ : ℕ → ℕ := prependTag e (prependTag i (fun _ ↦ 0))
  have hx₀_comp : Computable x₀ := by
    have hc_base : Computable (fun n : ℕ ↦ if n = 0 then e else if n = 1 then i else 0) :=
      computable_ite_prop (computable_eq.comp Computable.id (Computable.const 0))
        (Computable.const e)
        (computable_ite_prop (computable_eq.comp Computable.id (Computable.const 1))
          (Computable.const i) (Computable.const 0))
    refine hc_base.of_eq fun n ↦ ?_
    cases n with
    | zero => simp [x₀]
    | succ m => cases m <;> simp [x₀]
  obtain ⟨wz₀, hwz₀, _, _⟩ := hpt x₀ (by rw [totJump_dom]; trivial)
  have hwz₀_comp : Computable wz₀ := hcΦ.computable_of_mem hx₀_comp hwz₀
  have hsnd₀_comp : Computable (sndStream wz₀) :=
    (hwz₀_comp.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
      Computable.id))).of_eq fun m ↦ (sndStream_apply wz₀ m).symm
  have hne_p₁ : sndStream wz₀ ≠ domJumpOne := fun heq ↦ by
    rw [heq] at hsnd₀_comp
    exact not_computable_domJump_zero hsnd₀_comp
  have hex_diff : ∃ m₀ : ℕ, sndStream wz₀ m₀ ≠ domJumpOne m₀ := by
    by_contra hall; push Not at hall; exact hne_p₁ (funext hall)
  obtain ⟨m₀, hm₀⟩ := hex_diff
  obtain ⟨M, hM⟩ := hcΦ.isType2Continuous.exists_cylinder_eq_of_mem hwz₀ (2 * m₀ + 2)
  let x₁ : ℕ → ℕ := prependTag e (prependTag i (zerosPad M (prependTag 1 domJumpOne)))
  have hx₁_cyl : x₁ ∈ PiNat.cylinder x₀ M :=
    PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
      cases j with
      | zero => simp [x₁, x₀]
      | succ j₁ =>
        cases j₁ with
        | zero => simp [x₁, x₀]
        | succ d => simp [x₁, x₀, show d < M by omega]
  obtain ⟨wz₁, hwz₁, _, hK₁⟩ := hpt x₁ (by rw [totJump_dom]; trivial)
  have hwz₁_ndom : wz₁ ∉ (compProd wPi02Pi01 oneSidedCounterexample).dom := by
    rw [compProd_dom]; rintro ⟨hsnd_dom, _⟩
    rw [mem_oneSidedCounterexample_realizerDom_iff] at hsnd_dom
    have heq_coord : sndStream wz₁ m₀ = sndStream wz₀ m₀ := by
      rw [sndStream_apply, sndStream_apply]
      exact hM x₁ hx₁_cyl wz₁ hwz₁ (2 * m₀ + 1) (by omega)
    exact hm₀ (heq_coord.symm.trans (congrFun hsnd_dom m₀))
  have h0_tot : (fun _ : ℕ ↦ 0) ∈
      (totalize (compProd wPi02Pi01 oneSidedCounterexample)).toMultifunction wz₁ := by
    rw [totalize_toMultifunction_of_notMem_dom hwz₁_ndom]; trivial
  obtain ⟨out, hout_Ψ, hout_tj⟩ := hK₁ (fun _ ↦ 0) h0_tot
  have hvalid₁ : totJumpValid oneSidedCounterexample e i
      (zerosPad M (prependTag 1 domJumpOne)) := by
    rw [totJumpValid_iff]
    refine ⟨⟨domJumpOne, by rw [he, skipOne1_zerosPad]; exact Part.mem_some _,
      by rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_dom_iff]⟩,
      fun r hr q hq ↦ ?_⟩
    rw [he, skipOne1_zerosPad, Part.mem_some_iff] at hr; subst hr
    rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_toMultifunction_iff] at hq
    rw [hi]; dsimp only
    rw [hq.2, sndStream_pairStream]
    exact Part.dom_iff_mem.mpr ⟨domJumpTwo, Part.mem_some _⟩
  have hout_eq : out = domJumpTwo := by
    have hmem := (mem_totJump_toMultifunction_iff.mp hout_tj)
      (by simpa [x₁] using hvalid₁)
    simp only [x₁, prependTag_zero, prependTag_succ, tailStream_prependTag] at hmem
    obtain ⟨r, hr, q, hq, hout_i⟩ := hmem
    rw [he, skipOne1_zerosPad, Part.mem_some_iff] at hr; subst hr
    rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_toMultifunction_iff] at hq
    rw [hi] at hout_i; dsimp only at hout_i
    rw [hq.2, sndStream_pairStream, Part.mem_some_iff] at hout_i
    exact hout_i
  subst hout_eq
  let G : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦
    Ψ (pairStream (prependTag e (prependTag i (zerosPad M (prependTag 1 p)))) (fun _ ↦ 0))
  have hcG : IsType2Computable G :=
    isType2Computable_comp_some Ψ hcΨ
      (isType2Computable_some_pair
        (isType2Computable_some_comp (g := prependTag e)
          (f := fun p ↦ prependTag i (zerosPad M (prependTag 1 p)))
          (isType2Computable_prependTag e)
          (isType2Computable_some_comp (g := prependTag i)
            (f := fun p ↦ zerosPad M (prependTag 1 p))
            (isType2Computable_prependTag i)
            (isType2Computable_some_comp (g := zerosPad M) (f := prependTag 1)
              (isType2Computable_zerosPad M) (isType2Computable_prependTag 1))))
        (IsType2Computable.const (Computable.const 0)))
  exact not_mem_isType2Computable_domJump domJumpOne hcG hout_Ψ

private def searchZeroStep (w : List ℕ) (_ : ℕ) : Option ℕ :=
  bif decide (w = []) then none
  else
    let bound := w.getD 0 0
    let zPre := w.tail
    bif (List.range zPre.length).any (fun m ↦ decide (bound ≤ m ∧ zPre[m]? = some 0))
    then some 0 else none

private lemma isPrefixConsistent_searchZeroStep : IsPrefixConsistent searchZeroStep := by
  refine isPrefixConsistent_iff.mpr fun u v huv _ b hb ↦ ?_
  cases u with
  | nil => simp [searchZeroStep] at hb
  | cons bound u' =>
    rcases huv with ⟨t, rfl⟩
    dsimp only [searchZeroStep] at hb ⊢
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero,
      List.cons_append, List.tail_cons] at hb ⊢
    cases hany : (List.range u'.length).any (fun m ↦ decide (bound ≤ m ∧ u'[m]? = some 0))
    · rw [hany] at hb; simp at hb
    · rw [hany] at hb
      simp only [Bool.cond_true, Option.some.injEq] at hb; subst hb
      obtain ⟨m, hm_lt, hm_ok⟩ := List.any_eq_true.mp hany
      rw [List.mem_range] at hm_lt
      have hany2 : (List.range (u' ++ t).length).any
          (fun m ↦ decide (bound ≤ m ∧ (u' ++ t)[m]? = some 0)) = true :=
        List.any_eq_true.mpr ⟨m, List.mem_range.mpr (by simp; omega), by
          rwa [List.getElem?_append_left hm_lt]⟩
      rw [hany2]; rfl

private noncomputable def searchZero : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep searchZeroStep)

private lemma isType2Computable_searchZero : IsType2Computable searchZero := by
  have hwt : Computable fun wk : List ℕ × ℕ ↦ wk.1.tail :=
    computable_list_tail.comp Computable.fst
  have hany : Computable fun wk : List ℕ × ℕ ↦
      (List.range wk.1.tail.length).any
        (fun m ↦ decide (wk.1.getD 0 0 ≤ m ∧ wk.1.tail[m]? = some 0)) :=
    computable_list_any (computable_list_range.comp (Computable.list_length.comp hwt))
      (computable_and.comp
        (computable_nat_le.comp
          (computable_list_getD0.comp (Computable.fst.comp Computable.fst) (Computable.const 0))
          Computable.snd)
        (computable_eq.comp (Computable.list_getElem?.comp (hwt.comp Computable.fst) Computable.snd)
          (Computable.const (some 0)))).to₂ |>.of_eq fun _ ↦
      congrArg _ (funext fun m ↦ by simp [Bool.decide_and])
  have hc_step : Computable₂ searchZeroStep :=
    (Computable.cond (computable_eq.comp Computable.fst (Computable.const ([] : List ℕ)))
      (Computable.const none)
      (Computable.cond hany (Computable.const (some 0)) (Computable.const none))).to₂
  exact IsType2Computable.of_step hc_step isPrefixConsistent_searchZeroStep
    fun _ _ ↦ isPrefixConsistent_searchZeroStep.mem_evalWordMachine_wordMachineOfStep_iff

private lemma searchZero_dom_iff (bound : ℕ) (z : ℕ → ℕ) :
    (searchZero (prependTag bound z)).Dom ↔ ∃ m ≥ bound, z m = 0 := by
  classical
  let s := prependTag bound z
  have hs_cons : ∀ L : ℕ, prefixWord s (L + 1) = bound :: prefixWord z L := fun L ↦ by
    simp [s, prefixWord_def, List.ofFn_succ]
  refine ⟨fun hdom ↦ ?_, fun ⟨m, hbm, hzm⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨N, hN⟩ :=
      (isPrefixConsistent_searchZeroStep.mem_evalWordMachine_wordMachineOfStep_iff.mp hq) 0
    cases N with
    | zero => simp [prefixWord_zero, searchZeroStep] at hN
    | succ L =>
      rw [hs_cons L] at hN; dsimp only [searchZeroStep] at hN
      simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero,
        List.tail_cons] at hN
      cases hany : (List.range (prefixWord z L).length).any
          (fun m ↦ decide (bound ≤ m ∧ (prefixWord z L)[m]? = some 0))
      · rw [hany] at hN; simp at hN
      · obtain ⟨m, hm_lt, hm_ok⟩ := List.any_eq_true.mp hany
        rw [List.mem_range, length_prefixWord] at hm_lt
        have hm_and := of_decide_eq_true hm_ok
        rw [getElem?_prefixWord z hm_lt, Option.some.injEq] at hm_and
        exact ⟨m, hm_and.1, hm_and.2⟩
  · refine Part.dom_iff_mem.mpr ⟨fun _ ↦ 0,
      isPrefixConsistent_searchZeroStep.mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun _ ↦ ⟨m + 2, ?_⟩⟩
    rw [hs_cons (m + 1)]; dsimp only [searchZeroStep]
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero, List.tail_cons]
    have hany : (List.range (prefixWord z (m + 1)).length).any
        (fun j ↦ decide (bound ≤ j ∧ (prefixWord z (m + 1))[j]? = some 0)) = true :=
      List.any_eq_true.mpr ⟨m, List.mem_range.mpr (by simp), by
        rw [getElem?_prefixWord z (Nat.lt_succ_self m)]; simp [hbm, hzm]⟩
    rw [hany]; rfl

private def nextZeroVal (idx : ℕ × ℕ → ℕ) (i : ℕ) (zPre qPre : List ℕ) (bound : ℕ) : Option ℕ :=
  (qPre[idx (i, bound)]?).bind fun v ↦
    if v = 1 then
      ((List.range zPre.length).filter fun m ↦ decide (bound ≤ m ∧ zPre[m]? = some 0)).head?
    else
      some bound

private def sHatWord (idx : ℕ × ℕ → ℕ) (i : ℕ) (zPre qPre : List ℕ) : ℕ → Option ℕ
  | 0 => nextZeroVal idx i zPre qPre 0
  | n + 1 => (sHatWord idx i zPre qPre n).bind fun prev ↦ nextZeroVal idx i zPre qPre (prev + 1)

private def sHatStep (idx : ℕ × ℕ → ℕ) (w : List ℕ) (n : ℕ) : Option ℕ :=
  bif decide (w = []) then none
  else sHatWord idx (w.getD 0 0) (evenWords w.tail) (oddWords w.tail) n

private lemma nextZeroVal_prefix (idx : ℕ × ℕ → ℕ) (i : ℕ) {z₁ z₂ q₁ q₂ : List ℕ}
    (hz : z₁ <+: z₂) (hq : q₁ <+: q₂) {bound b : ℕ}
    (h : nextZeroVal idx i z₁ q₁ bound = some b) :
    nextZeroVal idx i z₂ q₂ bound = some b := by
  obtain ⟨v, hv, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  rw [nextZeroVal, List.prefix_iff_getElem?.mp hq (idx (i, bound)) hlt, Option.bind_some]
  split_ifs at hbody ⊢ with hv1
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hz.length_le
    have hfc : (List.range z₁.length).filter (fun m ↦ decide (bound ≤ m ∧ z₂[m]? = some 0)) =
        (List.range z₁.length).filter (fun m ↦ decide (bound ≤ m ∧ z₁[m]? = some 0)) :=
      List.filter_congr fun m hm ↦ by
        have hm' := List.mem_range.mp hm
        rcases hz with ⟨t, rfl⟩; rw [List.getElem?_append_left hm']
    rw [hr, List.range_add, List.filter_append, hfc]
    cases hfl : (List.range z₁.length).filter (fun m ↦ decide (bound ≤ m ∧ z₁[m]? = some 0)) with
    | nil =>
      have hnone : ([] : List ℕ).head? = some b := hfl ▸ hbody
      cases hnone
    | cons a as =>
      have hcons : (a :: as).head? = some b := hfl ▸ hbody
      simpa using hcons
  · exact hbody

private lemma sHatWord_prefix (idx : ℕ × ℕ → ℕ) (i : ℕ) {z₁ z₂ q₁ q₂ : List ℕ}
    (hz : z₁ <+: z₂) (hq : q₁ <+: q₂) :
    ∀ {n b : ℕ}, sHatWord idx i z₁ q₁ n = some b → sHatWord idx i z₂ q₂ n = some b
  | 0, _, h => nextZeroVal_prefix idx i hz hq h
  | n + 1, _, h => by
      obtain ⟨prev, hp, hn⟩ := Option.bind_eq_some_iff.mp h
      rw [sHatWord, sHatWord_prefix idx i hz hq hp, Option.bind_some]
      exact nextZeroVal_prefix idx i hz hq hn

private lemma isPrefixConsistent_sHatStep (idx : ℕ × ℕ → ℕ) :
    IsPrefixConsistent (sHatStep idx) := by
  refine isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ ?_
  cases u with
  | nil => simp [sHatStep] at hb
  | cons i u' =>
    rcases huv with ⟨t, rfl⟩
    have hpre : u' <+: u' ++ t := List.prefix_append u' t
    dsimp only [sHatStep] at hb ⊢
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero,
      List.cons_append, List.tail_cons] at hb ⊢
    exact sHatWord_prefix idx i (evenWords_prefix hpre) (oddWords_prefix hpre) hb

private lemma computable_sHatStep {idx : ℕ × ℕ → ℕ} (hidx : Computable idx) :
    Computable₂ (sHatStep idx) := by
  have hnext : Computable fun u : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
      nextZeroVal idx u.1.1.1 u.1.1.2 u.1.2 u.2 := by
    have hq_get : Computable fun u : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
        u.1.2[idx (u.1.1.1, u.2)]? :=
      Computable.list_getElem?.comp (Computable.snd.comp Computable.fst)
        (hidx.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          Computable.snd))
    have hfilt : Computable fun uv : (((ℕ × List ℕ) × List ℕ) × ℕ) × ℕ ↦
        ((List.range uv.1.1.1.2.length).filter fun m ↦
          decide (uv.1.2 ≤ m ∧ uv.1.1.1.2[m]? = some 0)).head? :=
      computable_list_head?.comp
        (computable_list_filter
          (computable_list_range.comp (Computable.list_length.comp
            (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
          (computable_and.comp
            (computable_nat_le.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
              Computable.snd)
            (computable_eq.comp
              (Computable.list_getElem?.comp
                (Computable.snd.comp (Computable.fst.comp
                  (Computable.fst.comp (Computable.fst.comp Computable.fst))))
                Computable.snd)
              (Computable.const (some 0)))).to₂) |>.of_eq fun _ ↦
        congrArg List.head? (List.filter_congr fun m _ ↦ by simp [Bool.decide_and])
    exact Computable.option_bind hq_get
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 1))
        hfilt (Computable.option_some.comp (Computable.snd.comp Computable.fst))).to₂
  have hword : Computable fun u : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
      sHatWord idx u.1.1.1 u.1.1.2 u.1.2 u.2 := by
    refine (Computable.nat_rec Computable.snd
      (hnext.comp (Computable.fst.pair (Computable.const 0)))
      (Computable.option_bind (Computable.snd.comp Computable.snd)
        (hnext.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.succ.comp Computable.snd))).to₂).to₂).of_eq fun ⟨ctx, n⟩ ↦ ?_
    dsimp only; induction n with
    | zero => rfl
    | succ n ih => dsimp only [sHatWord]; rw [← ih]
  have hctx : Computable fun wn : List ℕ × ℕ ↦
      (((wn.1.getD 0 0, evenWords wn.1.tail), oddWords wn.1.tail), wn.2) :=
    (((computable_list_getD0.comp Computable.fst (Computable.const 0)).pair
      (computable_evenWords.comp (computable_list_tail.comp Computable.fst))).pair
      (computable_oddWords.comp (computable_list_tail.comp Computable.fst))).pair Computable.snd
  exact (Computable.cond (computable_eq.comp Computable.fst (Computable.const ([] : List ℕ)))
    (Computable.const none) (hword.comp hctx)).to₂

/-- **Proposition 3.11, Part 2** (`jump.tex:772-829`):
$\mathsf{tJ}(f) \not\le_{\mathrm{W}} \mathsf{T}(f * \mathsf{W})$ for
`f = oneSidedCounterexample`. -/
theorem not_weihrauchReducible_totJump_totalize_compProd_wPi02Pi01 :
    ¬ WeihrauchReducible (totJump oneSidedCounterexample)
        (totalize (compProd oneSidedCounterexample wPi02Pi01)) := by
  classical
  intro hred
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
    (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
      (by rw [totalize_ρX, compProd_ρX]) (by rw [totalize_ρY, compProd_ρY])).mp hred
  obtain ⟨e, he⟩ := exists_evalType2_eq IsType2Computable.id
  let decodeIB : ℕ → ℕ × ℕ := Denumerable.ofNat (ℕ × ℕ)
  have hc_dec1 : Computable (fun c : ℕ ↦ (decodeIB c).1) :=
    Computable.fst.comp (Primrec.ofNat (ℕ × ℕ)).to_comp
  have hc_dec2 : Computable (fun c : ℕ ↦ (decodeIB c).2) :=
    Computable.snd.comp (Primrec.ofNat (ℕ × ℕ)).to_comp
  have hc_tag_ib : IsType2Computable (fun s : ℕ → ℕ ↦
      Part.some (prependTag e (prependTag ((decodeIB (s 0)).1) (tailStream s)))) := by
    have hi_stream : IsType2Computable (fun s : ℕ → ℕ ↦
        Part.some (prependTag ((decodeIB (s 0)).1) (tailStream s))) := by
      have hp := isType2Computable_prependTag_coord0 isType2Computable_sndStream |>.comp
        (isType2Computable_some_pair
          (isType2Computable_some_comp (isType2Computable_mapCoord hc_dec1)
            (isType2Computable_precomp (Computable.const 0)))
          isType2Computable_tailStream)
      refine isType2Computable_congr hp fun s ↦ ?_
      simp only [Part.bind_some, sndStream_pairStream]
      congr 2
      exact pairStream_two_mul _ _ 0
    exact isType2Computable_some_comp (isType2Computable_prependTag e) hi_stream
  have hc_fam_G : IsType2Computable (fun s : ℕ → ℕ ↦
      ((Φ (prependTag e (prependTag ((decodeIB (s 0)).1) (tailStream s)))).map fun wz ↦
        prependTag ((decodeIB (s 0)).2) (sndStream wz)).bind searchZero) := by
    have hmap : IsType2Computable (fun s : ℕ → ℕ ↦
        (Φ (prependTag e (prependTag ((decodeIB (s 0)).1) (tailStream s)))).map fun wz ↦
          prependTag ((decodeIB (s 0)).2) (sndStream wz)) := by
      have hpair := (isType2Computable_prependTag_coord0
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)).comp
        ((isType2Computable_some_comp (isType2Computable_mapCoord hc_dec2)
          (isType2Computable_precomp (Computable.const 0))).pair
          (isType2Computable_comp_some Φ hcΦ hc_tag_ib))
      refine isType2Computable_congr hpair fun s ↦ Part.ext fun y ↦ ?_
      simp only [Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff, exists_eq_left]
      refine ⟨fun ⟨u, ⟨wz, hwz, hu⟩, hy⟩ ↦ ⟨wz, hwz, ?_⟩,
        fun ⟨wz, hwz, hy⟩ ↦ ⟨pairStream (fun _ ↦ (decodeIB (s 0)).2) wz, ⟨wz, hwz, rfl⟩, ?_⟩⟩
      · subst hu
        simpa only [sndStream_pairStream, show pairStream (fun _ ↦ (decodeIB (s 0)).2) wz 0 =
          (decodeIB (s 0)).2 from pairStream_two_mul _ _ 0] using hy.symm
      · simpa only [sndStream_pairStream, show pairStream (fun _ ↦ (decodeIB (s 0)).2) wz 0 =
          (decodeIB (s 0)).2 from pairStream_two_mul _ _ 0] using hy.symm
    exact isType2Computable_searchZero.comp hmap
  obtain ⟨idx, hprim_idx, hidx⟩ := exists_primrec_index_of_family (α := ℕ × ℕ)
    (F := fun ib p ↦ ((Φ (prependTag e (prependTag ib.1 p))).map fun wz ↦
      prependTag ib.2 (sndStream wz)).bind searchZero)
    ⟨_, hc_fam_G, fun ib p ↦ by
      simp only [prependTag_zero, tailStream_prependTag, decodeIB, Denumerable.ofNat_encode]⟩
  let sHat : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep (sHatStep idx))
  have hc_sHat : IsType2Computable sHat :=
    IsType2Computable.of_step (computable_sHatStep hprim_idx.to_comp)
      (isPrefixConsistent_sHatStep idx)
      fun _ _ ↦ (isPrefixConsistent_sHatStep idx).mem_evalWordMachine_wordMachineOfStep_iff
  have hc_eip : IsType2Computable (fun s : ℕ → ℕ ↦
      Part.some (prependTag e (prependTag (s 0) (fstStream (tailStream s))))) :=
    isType2Computable_some_comp (isType2Computable_prependTag e)
      (isType2Computable_prependTag_coord0
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_tailStream))
  have hc_u : IsType2Computable (fun s : ℕ → ℕ ↦
      (Φ (prependTag e (prependTag (s 0) (fstStream (tailStream s))))).map fun wz ↦
        prependTag (s 0) (pairStream (sndStream wz) (sndStream (tailStream s)))) := by
    have hstep := (isType2Computable_prependTag_coord0
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
        (isType2Computable_some_comp isType2Computable_sndStream
          (isType2Computable_some_comp isType2Computable_tailStream
            isType2Computable_fstStream)))).comp
      (IsType2Computable.id.pair (isType2Computable_comp_some Φ hcΦ hc_eip))
    refine isType2Computable_congr hstep fun s ↦ Part.ext fun y ↦ ?_
    simp only [PFun.id_apply, Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff,
      exists_eq_left]
    refine ⟨fun ⟨u, ⟨wz, hwz, hu⟩, hy⟩ ↦ ⟨wz, hwz, ?_⟩,
      fun ⟨wz, hwz, hy⟩ ↦ ⟨pairStream s wz, ⟨wz, hwz, rfl⟩, ?_⟩⟩
    · subst hu
      simpa only [fstStream_pairStream, sndStream_pairStream,
        show pairStream s wz 0 = s 0 from pairStream_two_mul _ _ 0] using hy.symm
    · simpa only [fstStream_pairStream, sndStream_pairStream,
        show pairStream s wz 0 = s 0 from pairStream_two_mul _ _ 0] using hy.symm
  let sHatOfS : (ℕ → ℕ) →. (ℕ → ℕ) := fun s ↦
    ((Φ (prependTag e (prependTag (s 0) (fstStream (tailStream s))))).map fun wz ↦
      prependTag (s 0) (pairStream (sndStream wz) (sndStream (tailStream s)))).bind sHat
  have hc_sHatOfS : IsType2Computable sHatOfS := hc_sHat.comp hc_u
  have hc_Ψ_in : IsType2Computable (fun s_sh : ℕ → ℕ ↦
      Part.some (pairStream
        (prependTag e (prependTag (fstStream s_sh 0) (fstStream (tailStream (fstStream s_sh)))))
        (pairStream (sndStream (tailStream (fstStream s_sh))) (sndStream s_sh)))) :=
    isType2Computable_some_pair
      (isType2Computable_some_comp
        (g := fun s ↦ prependTag e (prependTag (s 0) (fstStream (tailStream s))))
        (f := fstStream) hc_eip isType2Computable_fstStream)
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_sndStream
          (isType2Computable_some_comp isType2Computable_tailStream isType2Computable_fstStream))
        isType2Computable_sndStream)
  let G_diag : (ℕ → ℕ) →. (ℕ → ℕ) := fun s ↦
    ((PFun.id (ℕ → ℕ) s).bind fun s' ↦ (sHatOfS s).map (pairStream s')).bind fun s_sh ↦
      (Ψ (pairStream
        (prependTag e (prependTag (fstStream s_sh 0) (fstStream (tailStream (fstStream s_sh)))))
        (pairStream (sndStream (tailStream (fstStream s_sh))) (sndStream s_sh)))).map
        fun out k ↦ out k + 1
  have hc_G_diag : IsType2Computable G_diag :=
    (isType2Computable_map_some (isType2Computable_mapCoord Computable.succ)
      (isType2Computable_comp_some Ψ hcΨ hc_Ψ_in)).comp (IsType2Computable.id.pair hc_sHatOfS)
  obtain ⟨i₀, hi₀⟩ := exists_fixed_point_evalType2
    (F := fun i pq ↦ G_diag (prependTag i pq))
    ⟨G_diag, hc_G_diag, fun _ _ ↦ rfl⟩
  let x₀ : ℕ → ℕ := prependTag e (prependTag i₀ domJumpOne)
  obtain ⟨wz, hwz, _, hK⟩ := hpt x₀ (by rw [totJump_dom]; trivial)
  have hΦ_eq : Φ x₀ = Part.some wz := Part.eq_some_iff.mpr hwz
  have hdom_idx : ∀ bound : ℕ,
      (evalType2 (idx (i₀, bound)) domJumpOne).Dom ↔ ∃ m ≥ bound, sndStream wz m = 0 :=
    fun bound ↦ by
      rw [hidx (i₀, bound)]
      change (((Φ x₀).map fun wz' ↦ prependTag bound (sndStream wz')).bind searchZero).Dom ↔ _
      simp only [hΦ_eq, Part.map_some]
      rw [Part.bind_some (f := fun x ↦ searchZero x)]
      exact searchZero_dom_iff bound (sndStream wz)
  let u₀ : ℕ → ℕ := prependTag i₀ (pairStream (sndStream wz) domJumpTwo)
  have hu₀_cons : ∀ L : ℕ,
      prefixWord u₀ (2 * L + 1) = i₀ :: prefixWord (pairStream (sndStream wz) domJumpTwo) (2 * L) :=
    fun L ↦ by simp [u₀, prefixWord_def, List.ofFn_succ]
  have hnext_ex : ∀ bound : ℕ, ∃ L m : ℕ,
      nextZeroVal idx i₀ (prefixWord (sndStream wz) L) (prefixWord domJumpTwo L) bound = some m ∧
      bound ≤ m ∧ ((∃ j ≥ bound, sndStream wz j = 0) → sndStream wz m = 0) := fun bound ↦ by
    by_cases hex : ∃ j ≥ bound, sndStream wz j = 0
    · let m₀ := Nat.find hex
      have hm₀ : bound ≤ m₀ ∧ sndStream wz m₀ = 0 := Nat.find_spec hex
      have hmin : ∀ j < m₀, ¬ (bound ≤ j ∧ sndStream wz j = 0) := fun j hj ↦ Nat.find_min hex hj
      let L := max (idx (i₀, bound) + 1) (m₀ + 1)
      have hq_eq : domJumpTwo (idx (i₀, bound)) = 1 :=
        domJump_eq_one_iff.mpr ((hdom_idx bound).mpr hex)
      have hfl_pre : (List.range m₀).filter
          (fun m ↦ decide (bound ≤ m ∧ (prefixWord (sndStream wz) L)[m]? = some 0)) = [] := by
        rw [List.filter_eq_nil_iff]; intro j hj; rw [List.mem_range] at hj
        rw [getElem?_prefixWord _ (by omega : j < L)]
        simp only [Option.some.injEq, decide_eq_true_eq]
        exact hmin j hj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m₀ + 1 ≤ L by omega)
      have hlen_eq : (prefixWord (sndStream wz) L).length = m₀ + (d + 1) := by
        rw [length_prefixWord]; omega
      refine ⟨L, m₀, ?_, hm₀.1, fun _ ↦ hm₀.2⟩
      rw [nextZeroVal, getElem?_prefixWord domJumpTwo (by omega : idx (i₀, bound) < L),
        Option.bind_some, hq_eq]
      simp only [↓reduceIte]
      rw [hlen_eq, List.range_add, List.filter_append, hfl_pre, List.nil_append,
        List.range_succ_eq_map, List.map_cons, List.filter_cons, Nat.add_zero,
        getElem?_prefixWord (sndStream wz) (by omega : m₀ < L)]
      simp only [hm₀.1, hm₀.2, and_self, decide_true, ↓reduceIte, List.head?_cons]
    · let L := idx (i₀, bound) + 1
      have hq_eq : domJumpTwo (idx (i₀, bound)) = 0 :=
        domJump_eq_zero_iff.mpr (mt (hdom_idx bound).mp hex)
      refine ⟨L, bound, ?_, le_rfl, fun h ↦ (hex h).elim⟩
      rw [nextZeroVal, getElem?_prefixWord domJumpTwo (Nat.lt_succ_self _), Option.bind_some,
        hq_eq]
      simp
  have hword_ex : ∀ n : ℕ, ∃ L m : ℕ,
      sHatWord idx i₀ (prefixWord (sndStream wz) L) (prefixWord domJumpTwo L) n = some m ∧
      (∀ n' : ℕ, n = n' + 1 → ∀ L' p : ℕ,
        sHatWord idx i₀ (prefixWord (sndStream wz) L') (prefixWord domJumpTwo L') n' = some p →
        p < m) ∧
      ((∃ j ≥ m, sndStream wz j = 0) → sndStream wz m = 0) := by
    intro n; induction n with
    | zero =>
      obtain ⟨L, m, hm, hbm, hz0⟩ := hnext_ex 0
      refine ⟨L, m, hm, fun _ h ↦ by simp at h, fun ⟨j, _, hj⟩ ↦ hz0 ⟨j, Nat.zero_le j, hj⟩⟩
    | succ n ih =>
      obtain ⟨L₁, prev, hprev, _, _⟩ := ih
      obtain ⟨L₂, m, hm, hpm, hzm⟩ := hnext_ex (prev + 1)
      let L := max L₁ L₂
      have hpL : sHatWord idx i₀ (prefixWord (sndStream wz) L) (prefixWord domJumpTwo L) n =
          some prev :=
        sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_left L₁ L₂))
          (prefixWord_isPrefix_iff.mpr (le_max_left L₁ L₂)) hprev
      have hmL : nextZeroVal idx i₀ (prefixWord (sndStream wz) L) (prefixWord domJumpTwo L)
          (prev + 1) = some m :=
        nextZeroVal_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_right L₁ L₂))
          (prefixWord_isPrefix_iff.mpr (le_max_right L₁ L₂)) hm
      refine ⟨L, m, by rw [sHatWord, hpL, Option.bind_some, hmL], fun n' hn' L' p hp' ↦ ?_,
        fun ⟨j, hjm, hjz⟩ ↦ hzm ⟨j, by omega, hjz⟩⟩
      have hn_eq : n' = n := Nat.succ.inj hn'.symm
      subst n'
      have h1 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_left L L'))
        (prefixWord_isPrefix_iff.mpr (le_max_left L L')) hpL
      have h2 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_right L L'))
        (prefixWord_isPrefix_iff.mpr (le_max_right L L')) hp'
      have hp_eq : p = prev := Option.some.inj (h2.symm.trans h1)
      omega
  have hsHat_step_all : ∀ n : ℕ, ∃ N m : ℕ, sHatStep idx (prefixWord u₀ N) n = some m := fun n ↦ by
    obtain ⟨L, m, hm, _, _⟩ := hword_ex n
    refine ⟨2 * L + 1, m, ?_⟩
    rw [hu₀_cons L]; dsimp only [sHatStep]
    simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero, List.tail_cons,
      evenWords_prefixWord, oddWords_prefixWord, fstStream_pairStream, sndStream_pairStream]
    exact hm
  choose Nf s_fn hNf using hsHat_step_all
  have hs_mem : s_fn ∈ sHat u₀ :=
    (isPrefixConsistent_sHatStep idx).mem_evalWordMachine_wordMachineOfStep_iff.mpr
      fun n ↦ ⟨Nf n, hNf n⟩
  have hs_word : ∀ n : ℕ, ∃ L : ℕ,
      sHatWord idx i₀ (prefixWord (sndStream wz) L) (prefixWord domJumpTwo L) n = some (s_fn n) :=
    fun n ↦ by
      obtain ⟨L, m, hm, _, _⟩ := hword_ex n
      have hstepL : sHatStep idx (prefixWord u₀ (2 * L + 1)) n = some m := by
        rw [hu₀_cons L]; dsimp only [sHatStep]
        simp only [List.cons_ne_nil, decide_false, Bool.cond_false, List.getD_cons_zero,
          List.tail_cons, evenWords_prefixWord, oddWords_prefixWord, fstStream_pairStream,
          sndStream_pairStream]
        exact hm
      have hpc := isPrefixConsistent_iff.mp (isPrefixConsistent_sHatStep idx)
      have h1 := hpc ((prefixWord_isPrefix_iff (p := u₀)).mpr (le_max_left (Nf n) (2 * L + 1)))
        (hNf n)
      have h2 := hpc ((prefixWord_isPrefix_iff (p := u₀)).mpr (le_max_right (Nf n) (2 * L + 1)))
        hstepL
      exact ⟨L, Option.some.inj (h2.symm.trans h1) ▸ hm⟩
  have hs_strict : StrictMono s_fn := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨L, m, hm, hlt_prev, _⟩ := hword_ex (n + 1)
    obtain ⟨L', hL'⟩ := hs_word (n + 1)
    obtain ⟨L₀, hL₀⟩ := hs_word n
    have h1 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_left L L'))
      (prefixWord_isPrefix_iff.mpr (le_max_left L L')) hm
    have h2 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_right L L'))
      (prefixWord_isPrefix_iff.mpr (le_max_right L L')) hL'
    have hm_eq : m = s_fn (n + 1) := Option.some.inj (h1.symm.trans h2)
    exact hm_eq ▸ hlt_prev n rfl L₀ (s_fn n) hL₀
  have hpair_tot : pairStream domJumpTwo s_fn ∈
      (totalize (compProd oneSidedCounterexample wPi02Pi01)).toMultifunction wz := by
    by_cases hwz_dom : wz ∈ (compProd oneSidedCounterexample wPi02Pi01).dom
    · rw [totalize_toMultifunction_of_mem_dom hwz_dom, mem_compProd_toMultifunction_iff]
      rw [compProd_dom] at hwz_dom
      obtain ⟨hz_dom, hall_ev⟩ := hwz_dom
      have hfreq : ∃ᶠ m in Filter.atTop, sndStream wz m = 0 :=
        mem_wPi02Pi01_dom_iff.mp (by simpa [← toBaire_toMultifunction_dom, ← Problem.dom_eq]
          using hz_dom)
      have hs_w : s_fn ∈ wPi02Pi01.toMultifunction (sndStream wz) := by
        refine mem_wPi02Pi01_toMultifunction_iff.mpr ⟨hs_strict, fun n ↦ ?_⟩
        obtain ⟨L, m, hm, _, hz_imp⟩ := hword_ex n
        obtain ⟨L', hL'⟩ := hs_word n
        have h1 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_left L L'))
          (prefixWord_isPrefix_iff.mpr (le_max_left L L')) hm
        have h2 := sHatWord_prefix idx i₀ (prefixWord_isPrefix_iff.mpr (le_max_right L L'))
          (prefixWord_isPrefix_iff.mpr (le_max_right L L')) hL'
        have hm_eq : m = s_fn n := Option.some.inj (h1.symm.trans h2)
        rw [← hm_eq]
        exact hz_imp (Filter.frequently_atTop.mp hfreq m)
      obtain ⟨u_ev, hu_ev, hu_fdom⟩ := hall_ev s_fn (by simpa using hs_w)
      rw [mem_oneSidedCounterexample_realizerDom_iff] at hu_fdom; subst hu_fdom
      refine ⟨hz_dom, hall_ev, by simpa using hs_w, domJumpOne, by simpa using hu_ev, ?_⟩
      simp
    · rw [totalize_toMultifunction_of_notMem_dom hwz_dom]; trivial
  obtain ⟨out, hout_Ψ, hout_tj⟩ := hK (pairStream domJumpTwo s_fn) hpair_tot
  let s₀ := prependTag i₀ (pairStream domJumpOne domJumpTwo)
  have hsHat_s₀ : s_fn ∈ sHatOfS s₀ := by
    refine Part.mem_bind_iff.mpr ⟨u₀, (Part.mem_map_iff _).mpr ⟨wz, ?_, ?_⟩, hs_mem⟩
    · simpa [s₀, x₀] using hwz
    · simp [s₀, u₀]
  have hout_succ : (fun k ↦ out k + 1) ∈ evalType2 i₀ (pairStream domJumpOne domJumpTwo) := by
    rw [hi₀]
    refine Part.mem_bind_iff.mpr ⟨pairStream s₀ s_fn,
      Part.mem_bind_iff.mpr ⟨s₀, Part.mem_some s₀, (Part.mem_map_iff _).mpr ⟨s_fn, hsHat_s₀, rfl⟩⟩,
      (Part.mem_map_iff _).mpr ⟨out, ?_, rfl⟩⟩
    simp only [fstStream_pairStream, sndStream_pairStream, s₀, prependTag_zero,
      tailStream_prependTag]
    exact hout_Ψ
  have hvalid : totJumpValid oneSidedCounterexample e i₀ domJumpOne := by
    rw [totJumpValid_iff]
    refine ⟨⟨domJumpOne, by rw [he]; exact Part.mem_some _,
      by rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_dom_iff]⟩,
      fun r hr q hq ↦ ?_⟩
    rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr
    rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_toMultifunction_iff] at hq
    rw [hq.2]; exact Part.dom_iff_mem.mpr ⟨fun k ↦ out k + 1, hout_succ⟩
  have hout_self : out ∈ evalType2 i₀ (pairStream domJumpOne domJumpTwo) := by
    have hmem := (mem_totJump_toMultifunction_iff.mp hout_tj) (by simpa [x₀] using hvalid)
    simp only [x₀, prependTag_zero, prependTag_succ, tailStream_prependTag] at hmem
    obtain ⟨r, hr, q, hq, hout_i⟩ := hmem
    rw [he, PFun.id_apply, Part.mem_some_iff] at hr; subst hr
    rw [toBaire_oneSidedCounterexample, mem_oneSidedCounterexample_toMultifunction_iff] at hq
    rwa [hq.2] at hout_i
  have heq0 := congrFun (Part.mem_unique hout_self hout_succ) 0
  omega

/-- **Proposition 3.11** (`jump.tex:746-829`): there exists a computational problem $f$ (with
non-empty domain) such that $\mathsf{tJ}(f) \not\le_{\mathrm{W}} \mathsf{T}(\mathsf{W} * f)$ and
$\mathsf{tJ}(f) \not\le_{\mathrm{W}} \mathsf{T}(f * \mathsf{W})$. -/
theorem exists_not_weihrauchReducible_totJump_one_sided_compProd_wPi02Pi01 :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.dom.Nonempty ∧
      ¬ WeihrauchReducible (totJump f) (totalize (compProd wPi02Pi01 f)) ∧
      ¬ WeihrauchReducible (totJump f) (totalize (compProd f wPi02Pi01)) :=
  ⟨oneSidedCounterexample, oneSidedCounterexample_dom_nonempty,
    not_weihrauchReducible_totJump_totalize_wPi02Pi01_compProd,
    not_weihrauchReducible_totJump_totalize_compProd_wPi02Pi01⟩

end OneSidedCounterexample

end Papers.arxiv_2402_13163
