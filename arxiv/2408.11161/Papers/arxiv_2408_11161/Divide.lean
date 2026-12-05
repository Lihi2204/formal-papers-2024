module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.DivideCost
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algorithm `DIVIDE_k`, Theorem 5, and Corollary 6

Online implementation of Algorithm `DIVIDE_k` and proofs of Theorem 5 (`\label{main}`,
`main.tex:231-233`) and Corollary 6 (`main.tex:253-255`) from Section 3 of Csaba and Nagy-György,
*On the Advice Complexity of Online Matching on the Line* (`arXiv:2408.11161`).

## Main definitions

- `Papers.arxiv_2408_11161.divideStepDecision`: causal online step matching request `i` via
  either block subroutine `A` on unmarked servers `U ∩ S_b` or budget-guided `LR` on marked
  servers `M`.
- `Papers.arxiv_2408_11161.algorithmDivide`: Algorithm `DIVIDE_k` as an `OnlineAdviceAlg`.

## Main results

- `Papers.arxiv_2408_11161.theorem_divide_competitive_and_advice`: Theorem 5 (`main.tex:231-233`)
  for all `1 ≤ k ≤ n` and `2 ≤ N`, giving competitive ratio `c ⌈n/k⌉`, additive term `k * b`, and
  exact advice length `(k - 1) * (2 * (Nat.log 2 N + 1) + 5 * (Nat.log 2 n + 1) + 1)`.
- `Papers.arxiv_2408_11161.theorem_divide_competitive_of_dvd`: exact `c (n / k)` form when
  `k ∣ n`.
- `Papers.arxiv_2408_11161.theorem_divide_real_log_advice`: explicit `O(k (log N + log n))`
  real-logarithm form of Theorem 5.
- `Papers.arxiv_2408_11161.corollary_divide_poly_N`,
  `Papers.arxiv_2408_11161.corollary_divide_poly_N_of_dvd`: Corollary 6 (`main.tex:253-255`) for
  polynomial span `N = n ^ d`.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Online Algorithm `DIVIDE_k` (`main.tex:183-227`) -/

/-- Unmarked block-`b` subroutine branch of `divideStepDecision`. -/
private noncomputable def divideStepUnmarked (A : OnlineAlg) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (s : Fin n → ℝ) (i : Fin n) (reqPrefix : Fin (i.1 + 1) → ℝ)
    (adv : DivideAdvice k) (b : Fin k) : Fin n := by
  classical
  let U_srv := unmarkedServers n k hk hkn adv b
  let eSrv := U_srv.orderEmbOfFin rfl
  let P := Finset.univ.filter fun u : Fin (i.1 + 1) ↦
    routedUnmarkedPrefix s k hk hkn N adv i reqPrefix u = true ∧
    requestBlock s k hk hkn (reqPrefix u) = b
  let eP := P.orderEmbOfFin rfl
  exact if ht : P.card - 1 < U_srv.card ∧ 1 ≤ P.card then
    let t := P.card - 1
    eSrv (A.step ⟨t, ht.1⟩ (s ∘ eSrv)
      (fun v : Fin (t + 1) ↦ reqPrefix (eP ⟨v.1, by omega⟩)))
  else
    ⟨0, by omega⟩

/-- Causal online decision of Algorithm `DIVIDE_k` at request index `i`, using only servers `s`,
request prefix `reqPrefix : Fin (i + 1) → ℝ`, and decoded advice `adv`. -/
noncomputable def divideStepDecision (A : OnlineAlg) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (N : ℕ) (s : Fin n → ℝ) (i : Fin n) (reqPrefix : Fin (i.1 + 1) → ℝ)
    (adv : DivideAdvice k) : Fin n := by
  classical
  let x := reqPrefix ⟨i.1, by omega⟩
  let b := requestBlock s k hk hkn x
  exact if routedUnmarkedPrefix s k hk hkn N adv i reqPrefix ⟨i.1, by omega⟩ = true then
    divideStepUnmarked A hk hkn N s i reqPrefix adv b
  else
    let M_srv := markedServers n k adv
    let eSrv := M_srv.orderEmbOfFin rfl
    let P := Finset.univ.filter fun u : Fin (i.1 + 1) ↦
      routedUnmarkedPrefix s k hk hkn N adv i reqPrefix u = false
    let eP := P.orderEmbOfFin rfl
    if ht : P.card - 1 < M_srv.card ∧ 1 ≤ P.card then
      let t := P.card - 1
      let st := lrBudgetReplayState (s ∘ eSrv) (divideBudget s k hk hkn N adv) t
        (fun v : Fin t ↦ reqPrefix (eP ⟨v.1, by omega⟩))
      have hU : st.1.Nonempty := Finset.card_pos.mp (by
        rw [lrBudgetReplayState_card (s ∘ eSrv) _ t (le_of_lt ht.1)]
        omega)
      eSrv (lrStepWithBudget (s ∘ eSrv) st.1 x hU st.2).1
    else
      ⟨0, by omega⟩

/-- Algorithm `DIVIDE_k` (`main.tex:183-227`) as an `OnlineAdviceAlg` parameterized by an
advice-free block subroutine `A`, block count `k`, and span bound `N`. At step `0` (when
`1 ≤ k ≤ n`) it reads the fixed-width preprocessing advice of length `divideAdviceBits n k N`; all
subsequent steps read `0` additional advice bits. -/
noncomputable def algorithmDivide (A : OnlineAlg) (k N : ℕ) : OnlineAdviceAlg where
  step {n} i s reqPrefix pastBits curBits :=
    if hk : 1 ≤ k ∧ k ≤ n then
      let L := divideAdviceBits n k N
      if i.1 = 0 then
        if curBits.length < L then none
        else
          let adv := decodeDivideAdvice n k N (curBits.take L)
          some (divideStepDecision A hk.1 hk.2 N s i reqPrefix adv)
      else
        let adv := decodeDivideAdvice n k N (pastBits.take L)
        some (divideStepDecision A hk.1 hk.2 N s i reqPrefix adv)
    else
      some i

/-! ### Prefix-embedding alignment and permutation assembly -/

/-- Prefix-index alignment: for a filtered subset `Q ⊆ Fin n` and an element `i ∈ Q`, the prefix
set `P = {u : Fin (i + 1) | ⟨u.1, _⟩ ∈ Q}` satisfies `P.card - 1 < Q.card`, `1 ≤ P.card`,
`Q.orderEmbOfFin rfl ⟨P.card - 1, _⟩ = i`, and for all `v < P.card`,
`(P.orderEmbOfFin rfl v).1 = (Q.orderEmbOfFin rfl ⟨v.1, _⟩).1`. -/
private theorem prefix_filter_orderEmb {n : ℕ} (Q : Finset (Fin n)) {i : Fin n} (hi : i ∈ Q) :
    let P : Finset (Fin (i.1 + 1)) :=
      Finset.univ.filter fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n) ∈ Q
    1 ≤ P.card ∧
    P.card - 1 < Q.card ∧
    (∀ v : Fin P.card,
      (P.orderEmbOfFin rfl v).1 =
        (Q.orderEmbOfFin rfl ⟨v.1, lt_of_lt_of_le v.2 (by
          have hsub : P.image (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n)) ⊆ Q := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            exact (Finset.mem_filter.mp hu).2
          have hinj : Function.Injective (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n)) :=
            fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv)
          calc P.card = (P.image (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n))).card :=
                (Finset.card_image_of_injective P hinj).symm
            _ ≤ Q.card := Finset.card_le_card hsub)⟩).1) ∧
    Q.orderEmbOfFin rfl ⟨P.card - 1, by
      have hpos : 1 ≤ P.card := Finset.card_pos.mpr
        ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
      have hsub : P.image (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n)) ⊆ Q := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      have hinj : Function.Injective (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n)) :=
        fun a b h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; exact hv)
      have hle : P.card ≤ Q.card := by
        calc P.card = (P.image (fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n))).card :=
              (Finset.card_image_of_injective P hinj).symm
          _ ≤ Q.card := Finset.card_le_card hsub
      omega⟩ = i := by
  classical
  intro P
  let emb : Fin (i.1 + 1) ↪o Fin n := Fin.castLEOrderEmb (by omega)
  let A : Finset (Fin n) := P.image emb
  have hA_card : A.card = P.card := Finset.card_image_of_injective P emb.injective
  have hA_eq : A = Q.filter fun j : Fin n ↦ j.1 ≤ i.1 := by
    ext j
    simp only [A, P, emb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, huQ, rfl⟩
      exact ⟨huQ, by dsimp; omega⟩
    · rintro ⟨hjQ, hle⟩
      exact ⟨⟨j.1, by omega⟩, hjQ, Fin.ext rfl⟩
  have hAB : A ⊆ Q := by rw [hA_eq]; exact Finset.filter_subset _ Q
  have hdown : ∀ x ∈ Q, ∀ y ∈ A, x ≤ y → x ∈ A := by
    intro x hxQ y hyA hxy
    rw [hA_eq] at hyA ⊢
    simp only [Finset.mem_filter] at hyA ⊢
    have hxyv : x.1 ≤ y.1 := hxy
    exact ⟨hxQ, le_trans hxyv hyA.2⟩
  have hpos : 1 ≤ P.card := Finset.card_pos.mpr
    ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩
  have hleQ : P.card ≤ Q.card := by rw [← hA_card]; exact Finset.card_le_card hAB
  -- Order embedding composition: emb ∘ P.orderEmbOfFin rfl = A.orderEmbOfFin hA_card
  let g : Fin P.card ↪o Fin n := (P.orderEmbOfFin rfl).trans emb
  have hg_mem : ∀ v : Fin P.card, g v ∈ A := fun v ↦
    Finset.mem_image_of_mem emb (Finset.orderEmbOfFin_mem P rfl v)
  have hg_eq : ⇑g = ⇑(A.orderEmbOfFin hA_card) :=
    Finset.orderEmbOfFin_unique hA_card hg_mem g.strictMono
  have hA_init : ∀ v : Fin P.card,
      A.orderEmbOfFin hA_card v = Q.orderEmbOfFin rfl ⟨v.1, by omega⟩ := by
    intro v
    have h1 := orderEmbOfFin_initial_segment hAB hdown ⟨v.1, by omega⟩
    have hord : ∀ (m₁ m₂ : ℕ) (h1 : A.card = m₁) (h2 : A.card = m₂) (hm : m₁ = m₂)
        (a : Fin m₁), A.orderEmbOfFin h1 a = A.orderEmbOfFin h2 ⟨a.1, by omega⟩ := by
      rintro m _ h1 h2 rfl a; rfl
    rw [← hord P.card A.card hA_card rfl hA_card.symm v] at h1
    exact h1
  have hpt : ∀ v : Fin P.card,
      (P.orderEmbOfFin rfl v).1 = (Q.orderEmbOfFin rfl ⟨v.1, by omega⟩).1 := by
    intro v
    have h1 : g v = A.orderEmbOfFin hA_card v := congrFun hg_eq v
    rw [hA_init v] at h1
    exact congrArg Fin.val h1
  -- Show last element of P is ⟨i.1, _⟩, hence Q.orderEmbOfFin rfl ⟨P.card - 1, _⟩ = i
  have hlast_P : P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩ = ⟨i.1, by omega⟩ := by
    have hiP : (⟨i.1, by omega⟩ : Fin (i.1 + 1)) ∈ P := by simpa [P] using hi
    have hir : (⟨i.1, by omega⟩ : Fin (i.1 + 1)) ∈ Set.range (P.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hiP
    rcases hir with ⟨w, hw⟩
    have hle1 : P.orderEmbOfFin rfl w ≤ P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩ :=
      (P.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (by omega))
    have hle2 : (P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩).1 ≤ i.1 := by
      have := (P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩).2; omega
    have hle1v : i.1 ≤ (P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩).1 := by
      have := congrArg Fin.val hw
      have h1 : (P.orderEmbOfFin rfl w).1 ≤ (P.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩).1 := hle1
      dsimp only at this
      omega
    exact Fin.ext (le_antisymm hle2 hle1v)
  have hlast_Q : Q.orderEmbOfFin rfl ⟨P.card - 1, by omega⟩ = i := by
    apply Fin.ext
    rw [← hpt ⟨P.card - 1, by omega⟩, hlast_P]
  exact ⟨hpos, by omega, hpt, hlast_Q⟩

/-- Helper: `orderEmbOfFin` with equal-length proof `h : Q.card = m` agrees with
`orderEmbOfFin rfl`. -/
private theorem orderEmbOfFin_cast_apply {n m : ℕ} (Q : Finset (Fin n)) (h : Q.card = m)
    (v : Fin Q.card) :
    Q.orderEmbOfFin h ⟨v.1, by omega⟩ = Q.orderEmbOfFin rfl v := by
  subst h
  rfl

/-- Core execution and competitiveness theorem for Algorithm `DIVIDE_k` (`main.tex:231-251`). -/
theorem theorem_divide_competitive_and_advice
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k N : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 2 ≤ N)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    (r : Fin n → ℤ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmDivide A k N).HasRun s (fun i ↦ (r i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (r i : ℝ)) π ≤
        c ((n + k - 1) / k) * optimalCost s (fun i ↦ (r i : ℝ)) + (k : ℝ) * b_add ∧
      pos (Fin.last n) ≤ divideAdviceBits n k N := by
  classical
  obtain ⟨hA, hb_nonneg, hA_bound⟩ := OnlineAlg.isCompetitive_iff.mp hcomp
  let rR : Fin n → ℝ := fun i ↦ (r i : ℝ)
  let adv := buildDivideAdvice s k hk hkn N r
  let L := divideAdviceBits n k N
  let enc := encodeDivideAdvice n k N adv
  have henc_len : enc.length = L := encodeDivideAdvice_length n k N adv
  have hdec : decodeDivideAdvice n k N enc = adv :=
    decodeDivideAdvice_encode (buildDivideAdvice_bounded s hk hkn N r)
  let φ : ℕ → Bool := fun j ↦ enc.getD j false
  have hslice_enc : tapeSlice φ 0 L = enc := by
    refine List.ext_getElem (by simp [henc_len]) fun j h1 h2 ↦ ?_
    rw [tapeSlice_getElem]
    simp only [zero_add, φ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]
  let pos : Fin (n + 1) → ℕ := fun t ↦ if t.1 = 0 then 0 else L
  -- Subinstances: marked pool M and unmarked block pools U_b
  let M_srv := markedServers n k adv
  let M_req := routedMarkedReq s k hk hkn N adv rR
  have hM_card : M_req.card = M_srv.card := card_routedMarked_eq_markedServers hs hk hkn N r
  let sM : Fin M_srv.card → ℝ := s ∘ M_srv.orderEmbOfFin rfl
  let rM : Fin M_srv.card → ℝ := rR ∘ M_req.orderEmbOfFin hM_card
  have hsM : Monotone sM := hs.comp (M_srv.orderEmbOfFin rfl).monotone
  have hbud : ValidLeftBudget sM rM (divideBudget s k hk hkn N adv) :=
    validLeftBudget_divideBudget hk hkn hN hs hs0 hsN r
  obtain ⟨πM, hπM_eq, _, hπM_opt⟩ := lrRunWithBudget_optimal hsM hbud
  -- Unmarked block permutations
  let U_srv (b : Fin k) := unmarkedServers n k hk hkn adv b
  let U_req (b : Fin k) := routedUnmarkedReq s k hk hkn N adv rR b
  have hU_card (b : Fin k) : (U_req b).card = (U_srv b).card :=
    card_routedUnmarked_eq_unmarkedServers hs hk hkn N r b
  let sU (b : Fin k) : Fin (U_srv b).card → ℝ := s ∘ (U_srv b).orderEmbOfFin rfl
  let rU (b : Fin k) : Fin (U_srv b).card → ℝ := rR ∘ (U_req b).orderEmbOfFin (hU_card b)
  have hsU (b : Fin k) : Monotone (sU b) := hs.comp ((U_srv b).orderEmbOfFin rfl).monotone
  let πU (b : Fin k) : Equiv.Perm (Fin (U_srv b).card) := A.matching hA (sU b) (rU b) (hsU b)
  -- Global matching function f : Fin n → Fin n evaluated via divideStepDecision
  let f : Fin n → Fin n := fun i ↦
    divideStepDecision A hk hkn N s i (fun u ↦ rR ⟨u.1, by omega⟩) adv
  -- Key agreement lemma: f maps M_req via πM into M_srv and U_req b via πU b into U_srv b
  have hf_M : ∀ v : Fin M_srv.card,
      f (M_req.orderEmbOfFin hM_card v) = M_srv.orderEmbOfFin rfl (πM v) := by
    intro v
    let i := M_req.orderEmbOfFin hM_card v
    have hiM : i ∈ M_req := Finset.orderEmbOfFin_mem M_req hM_card v
    have hrouted : isRoutedUnmarked s k hk hkn N adv rR i = false :=
      mem_routedMarkedReq.mp hiM
    have hpref_eq : ∀ u : Fin (i.1 + 1),
        routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩) u =
          isRoutedUnmarked s k hk hkn N adv rR ⟨u.1, by omega⟩ :=
      fun u ↦ routedUnmarkedPrefix_eq_isRoutedUnmarked s hk hkn N adv rR i u
    dsimp only [f]
    unfold divideStepDecision
    dsimp only
    have hcond : routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩)
        ⟨i.1, by omega⟩ ≠ true := by
      rw [hpref_eq ⟨i.1, by omega⟩]
      have hself : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hself, hrouted]
      exact Bool.false_ne_true
    rw [ite_eq_right hcond]
    -- Show P matches prefix_filter_orderEmb M_req hiM
    let P_alg := Finset.univ.filter fun u : Fin (i.1 + 1) ↦
      routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩) u = false
    let P_ref := Finset.univ.filter fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n) ∈ M_req
    have hP_eq : P_alg = P_ref := by
      ext u
      simp only [P_alg, P_ref, Finset.mem_filter, Finset.mem_univ, true_and, hpref_eq u]
      exact mem_routedMarkedReq.symm
    obtain ⟨hpos, hlt, hpt, hlast⟩ := prefix_filter_orderEmb M_req hiM
    change 1 ≤ P_ref.card at hpos
    change P_ref.card - 1 < M_req.card at hlt
    have hcard_P : P_alg.card = P_ref.card := congrArg Finset.card hP_eq
    have ht_cond : P_alg.card - 1 < M_srv.card ∧ 1 ≤ P_alg.card := ⟨by omega, by omega⟩
    rw [dite_eq_left ht_cond]
    -- Align t := P_alg.card - 1 with v.1
    have htv : P_ref.card - 1 = v.1 := by
      have h1 : M_req.orderEmbOfFin hM_card ⟨P_ref.card - 1, by omega⟩ =
          M_req.orderEmbOfFin rfl ⟨P_ref.card - 1, by omega⟩ :=
        orderEmbOfFin_cast_apply M_req hM_card ⟨P_ref.card - 1, by omega⟩
      rw [hlast] at h1
      exact congrArg Fin.val ((M_req.orderEmbOfFin hM_card).injective h1)
    have htv_alg : P_alg.card - 1 = v.1 := by omega
    rw [hπM_eq v]
    congr 1
    -- Compare lrStepWithBudget at replay state of length P_alg.card - 1 vs lrRunWithBudget at v
    have hrep := lrRunWithBudget_eq_replay sM rM (divideBudget s k hk hkn N adv) v
    dsimp only at hrep
    rw [hrep]
    have hstate_eq :
        lrBudgetReplayState sM (divideBudget s k hk hkn N adv) (P_alg.card - 1)
          (fun a : Fin (P_alg.card - 1) ↦
            rR ⟨(P_alg.orderEmbOfFin rfl ⟨a.1, by omega⟩).1, by omega⟩) =
        lrBudgetReplayState sM (divideBudget s k hk hkn N adv) v.1
          (fun a : Fin v.1 ↦ rM ⟨a.1, by omega⟩) := by
      have hcast : ∀ (t₁ t₂ : ℕ) (ht : t₁ = t₂) (g₁ : Fin t₁ → ℝ) (g₂ : Fin t₂ → ℝ),
          (∀ a : Fin t₁, g₁ a = g₂ ⟨a.1, by omega⟩) →
          lrBudgetReplayState sM (divideBudget s k hk hkn N adv) t₁ g₁ =
          lrBudgetReplayState sM (divideBudget s k hk hkn N adv) t₂ g₂ := by
        rintro t _ rfl g₁ g₂ hg
        congr 1
        ext a
        exact hg a
      refine hcast (P_alg.card - 1) v.1 htv_alg _ _ fun a ↦ ?_
      have hord_P : (P_alg.orderEmbOfFin rfl ⟨a.1, by omega⟩).1 =
          (P_ref.orderEmbOfFin rfl ⟨a.1, by omega⟩).1 := by
        have hfun : ∀ (A₁ A₂ : Finset (Fin (i.1 + 1))) (h : A₁ = A₂) (k : ℕ)
            (h1 : k < A₁.card) (h2 : k < A₂.card),
            (A₁.orderEmbOfFin rfl ⟨k, h1⟩).1 = (A₂.orderEmbOfFin rfl ⟨k, h2⟩).1 := by
          rintro A _ rfl k h1 h2; rfl
        exact hfun P_alg P_ref hP_eq a.1 (by omega) (by omega)
      have ha_lt : a.1 < P_ref.card := by omega
      have hpt_a := hpt ⟨a.1, ha_lt⟩
      have hcast_Q := orderEmbOfFin_cast_apply M_req hM_card ⟨a.1, by omega⟩
      dsimp only [rM, Function.comp_apply]
      congr 1
      apply Fin.ext
      rw [hord_P, hpt_a]
      exact congrArg Fin.val hcast_Q.symm
    have hstep_congr : ∀ {st₁ st₂ : Finset (Fin M_srv.card) × (ℝ → ℕ)} (hst : st₁ = st₂)
        (h1 : st₁.1.Nonempty) (h2 : st₂.1.Nonempty),
        (lrStepWithBudget sM st₁.1 (rR i) h1 st₁.2).1 =
          (lrStepWithBudget sM st₂.1 (rR i) h2 st₂.2).1 := by
      rintro st _ rfl h1 h2; rfl
    exact hstep_congr hstate_eq _ _
  have hf_U : ∀ (b : Fin k) (v : Fin (U_srv b).card),
      f ((U_req b).orderEmbOfFin (hU_card b) v) = (U_srv b).orderEmbOfFin rfl (πU b v) := by
    intro b v
    let i := (U_req b).orderEmbOfFin (hU_card b) v
    have hiU : i ∈ U_req b := Finset.orderEmbOfFin_mem (U_req b) (hU_card b) v
    obtain ⟨hrouted, hblk⟩ := mem_routedUnmarkedReq.mp hiU
    have hpref_eq : ∀ u : Fin (i.1 + 1),
        routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩) u =
          isRoutedUnmarked s k hk hkn N adv rR ⟨u.1, by omega⟩ :=
      fun u ↦ routedUnmarkedPrefix_eq_isRoutedUnmarked s hk hkn N adv rR i u
    dsimp only [f]
    unfold divideStepDecision
    dsimp only
    have hcond : routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩)
        ⟨i.1, by omega⟩ = true := by
      rw [hpref_eq ⟨i.1, by omega⟩]
      have hself : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hself]
      exact hrouted
    rw [ite_eq_left hcond]
    have hblk' : requestBlock s k hk hkn (rR ⟨i.1, by omega⟩) = b := by
      have hself : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      rw [hself]
      exact hblk
    rw [hblk']
    unfold divideStepUnmarked
    dsimp only
    let P_alg := Finset.univ.filter fun u : Fin (i.1 + 1) ↦
      routedUnmarkedPrefix s k hk hkn N adv i (fun w ↦ rR ⟨w.1, by omega⟩) u = true ∧
      requestBlock s k hk hkn (rR ⟨u.1, by omega⟩) = b
    let P_ref := Finset.univ.filter fun u : Fin (i.1 + 1) ↦ (⟨u.1, by omega⟩ : Fin n) ∈ U_req b
    have hP_eq : P_alg = P_ref := by
      ext u
      simp only [P_alg, P_ref, Finset.mem_filter, Finset.mem_univ, true_and, hpref_eq u]
      exact mem_routedUnmarkedReq.symm
    obtain ⟨hpos, hlt, hpt, hlast⟩ := prefix_filter_orderEmb (U_req b) hiU
    change 1 ≤ P_ref.card at hpos
    change P_ref.card - 1 < (U_req b).card at hlt
    have hcard_P : P_alg.card = P_ref.card := congrArg Finset.card hP_eq
    have hcard_U := hU_card b
    have ht_cond : P_alg.card - 1 < (U_srv b).card ∧ 1 ≤ P_alg.card := ⟨by omega, by omega⟩
    rw [dite_eq_left ht_cond]
    have htv : P_ref.card - 1 = v.1 := by
      have h1 : (U_req b).orderEmbOfFin (hU_card b) ⟨P_ref.card - 1, by omega⟩ =
          (U_req b).orderEmbOfFin rfl ⟨P_ref.card - 1, by omega⟩ :=
        orderEmbOfFin_cast_apply (U_req b) (hU_card b) ⟨P_ref.card - 1, by omega⟩
      rw [hlast] at h1
      exact congrArg Fin.val (((U_req b).orderEmbOfFin (hU_card b)).injective h1)
    have htv_alg : P_alg.card - 1 = v.1 := by omega
    congr 1
    dsimp only [πU]
    rw [OnlineAlg.matching_apply, OnlineAlg.run_apply]
    have hstep_eq : ∀ (v₁ v₂ : Fin (U_srv b).card) (hv : v₁ = v₂)
        (g₁ : Fin (v₁.1 + 1) → ℝ) (g₂ : Fin (v₂.1 + 1) → ℝ),
        (∀ w : Fin (v₁.1 + 1), g₁ w = g₂ ⟨w.1, by omega⟩) →
        A.step v₁ (sU b) g₁ = A.step v₂ (sU b) g₂ := by
      rintro v₁ _ rfl g₁ g₂ hg
      congr 1
      ext w
      exact hg w
    refine hstep_eq ⟨P_alg.card - 1, ht_cond.1⟩ v (Fin.ext htv_alg) _ _ fun w ↦ ?_
    have hw_lt : w.1 < P_alg.card := by have := w.2; dsimp only at this; omega
    have hord_P : (P_alg.orderEmbOfFin rfl ⟨w.1, by omega⟩).1 =
        (P_ref.orderEmbOfFin rfl ⟨w.1, by omega⟩).1 := by
      have hfun : ∀ (A₁ A₂ : Finset (Fin (i.1 + 1))) (h : A₁ = A₂) (m : ℕ)
          (h1 : m < A₁.card) (h2 : m < A₂.card),
          (A₁.orderEmbOfFin rfl ⟨m, h1⟩).1 = (A₂.orderEmbOfFin rfl ⟨m, h2⟩).1 := by
        rintro A _ rfl m h1 h2; rfl
      exact hfun P_alg P_ref hP_eq w.1 (by omega) (by omega)
    have hw_ref : w.1 < P_ref.card := by omega
    have hpt_w := hpt ⟨w.1, hw_ref⟩
    have hcast_Q := orderEmbOfFin_cast_apply (U_req b) (hU_card b) ⟨w.1, by omega⟩
    dsimp only [rU, Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [hord_P, hpt_w]
    exact congrArg Fin.val hcast_Q.symm
  -- Prove f is injective, hence defines permutation π : Equiv.Perm (Fin n)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have hmem_case : ∀ i : Fin n,
        (∃ v : Fin M_srv.card, i = M_req.orderEmbOfFin hM_card v ∧
          f i = M_srv.orderEmbOfFin rfl (πM v) ∧ f i ∈ M_srv) ∨
        (∃ (b : Fin k) (v : Fin (U_srv b).card), i = (U_req b).orderEmbOfFin (hU_card b) v ∧
          f i = (U_srv b).orderEmbOfFin rfl (πU b v) ∧ f i ∈ U_srv b) := by
      intro i
      cases h : isRoutedUnmarked s k hk hkn N adv rR i
      · have hiM : i ∈ M_req := mem_routedMarkedReq.mpr h
        have hir : i ∈ Set.range (M_req.orderEmbOfFin hM_card) := by
          rw [Finset.range_orderEmbOfFin]; exact hiM
        rcases hir with ⟨v, hv⟩
        exact Or.inl ⟨v, hv.symm, hv ▸ hf_M v, (hv ▸ hf_M v) ▸ Finset.orderEmbOfFin_mem M_srv rfl _⟩
      · let b := requestBlock s k hk hkn (rR i)
        have hiU : i ∈ U_req b := mem_routedUnmarkedReq.mpr ⟨h, rfl⟩
        have hir : i ∈ Set.range ((U_req b).orderEmbOfFin (hU_card b)) := by
          rw [Finset.range_orderEmbOfFin]; exact hiU
        rcases hir with ⟨v, hv⟩
        exact Or.inr ⟨b, v, hv.symm, hv ▸ hf_U b v,
          (hv ▸ hf_U b v) ▸ Finset.orderEmbOfFin_mem (U_srv b) rfl _⟩
    rcases hmem_case i₁ with ⟨v₁, rfl, hf1, hm1⟩ | ⟨b₁, v₁, rfl, hf1, hu1⟩ <;>
    rcases hmem_case i₂ with ⟨v₂, rfl, hf2, hm2⟩ | ⟨b₂, v₂, rfl, hf2, hu2⟩
    · rw [hf1, hf2] at heq
      have hv : v₁ = v₂ := πM.injective ((M_srv.orderEmbOfFin rfl).injective heq)
      rw [hv]
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_unmarkedServers_marked hk hkn adv b₂) hu2
        (heq ▸ hm1)
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_unmarkedServers_marked hk hkn adv b₁) hu1
        (heq.symm ▸ hm2)
    · have hb : b₁ = b₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_unmarkedServers_of_ne hk hkn adv hne) hu1
          (heq ▸ hu2)
      subst hb
      rw [hf1, hf2] at heq
      have hv : v₁ = v₂ := (πU b₁).injective (((U_srv b₁).orderEmbOfFin rfl).injective heq)
      rw [hv]
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ_apply : ∀ i : Fin n, π i = f i := fun _ ↦ rfl
  -- Prove HasRun
  have hrun : (algorithmDivide A k N).HasRun s rR φ pos π := by
    refine OnlineAdviceAlg.HasRun.mk (by simp [pos]) (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp [pos]
      split_ifs <;> omega
    · refine ReadsFrom.mk ?_ fun len' hlt ↦ ?_
      · by_cases hi0 : i.1 = 0
        · have hcast0 : pos i.castSucc = 0 := by dsimp [pos]; rw [ite_eq_left hi0]
          have hsucc : pos i.succ = L := by dsimp [pos]
          rw [hcast0, hsucc, Nat.sub_zero, hslice_enc]
          unfold algorithmDivide
          dsimp only
          rw [dite_eq_left ⟨hk, hkn⟩, ite_eq_left hi0,
            ite_eq_right (show ¬ (enc.length < L) by omega),
            List.take_of_length_le (le_of_eq henc_len), hdec, hπ_apply]
        · have hcastL : pos i.castSucc = L := by dsimp [pos]; rw [ite_eq_right hi0]
          have hsuccL : pos i.succ = L := by dsimp [pos]
          rw [hcastL, hsuccL, Nat.sub_self, hslice_enc]
          unfold algorithmDivide
          dsimp only
          rw [dite_eq_left ⟨hk, hkn⟩, ite_eq_right hi0,
            List.take_of_length_le (le_of_eq henc_len), hdec, hπ_apply]
      · by_cases hi0 : i.1 = 0
        · have hcast0 : pos i.castSucc = 0 := by dsimp [pos]; rw [ite_eq_left hi0]
          have hsucc : pos i.succ = L := by dsimp [pos]
          rw [hcast0, hsucc, Nat.sub_zero] at hlt
          rw [hcast0]
          unfold algorithmDivide
          dsimp only
          rw [dite_eq_left ⟨hk, hkn⟩, ite_eq_left hi0,
            ite_eq_left (by rw [tapeSlice_length]; exact hlt)]
        · have hcastL : pos i.castSucc = L := by dsimp [pos]; rw [ite_eq_right hi0]
          have hsuccL : pos i.succ = L := by dsimp [pos]
          rw [hcastL, hsuccL, Nat.sub_self] at hlt
          omega
  -- Cost decomposition across M and all k blocks
  have hcost_eq : matchingCost s rR π =
      matchingCost sM rM πM + ∑ b : Fin k, matchingCost (sU b) (rU b) (πU b) := by
    rw [matchingCost_eq_sum]
    have hdisj_U : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun b ↦ U_req b) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i h1 h2
      rw [mem_routedUnmarkedReq] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hdisj_MU : Disjoint M_req (Finset.univ.biUnion U_req) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hb⟩
      rw [mem_routedMarkedReq] at h1
      rw [mem_routedUnmarkedReq] at hb
      rw [h1] at hb
      exact Bool.false_ne_true hb.1
    have hunion : M_req ∪ Finset.univ.biUnion U_req = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
        M_req, U_req, mem_routedMarkedReq, mem_routedUnmarkedReq]
      cases h : isRoutedUnmarked s k hk hkn N adv rR i
      · exact Or.inl rfl
      · exact Or.inr ⟨requestBlock s k hk hkn (rR i), rfl, rfl⟩
    rw [← hunion, Finset.sum_union hdisj_MU, Finset.sum_biUnion hdisj_U]
    congr 1
    · rw [matchingCost_eq_sum]
      refine (Finset.sum_bij (fun v _ ↦ M_req.orderEmbOfFin hM_card v)
        (fun v _ ↦ Finset.orderEmbOfFin_mem M_req hM_card v)
        (fun _ _ _ _ h ↦ (M_req.orderEmbOfFin hM_card).injective h)
        (fun i hi ↦ by
          have hir : i ∈ Set.range (M_req.orderEmbOfFin hM_card) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          rcases hir with ⟨v, rfl⟩
          exact ⟨v, Finset.mem_univ v, rfl⟩)
        (fun v _ ↦ by rw [hπ_apply, hf_M v]; rfl)).symm
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [matchingCost_eq_sum]
      refine (Finset.sum_bij (fun v _ ↦ (U_req b).orderEmbOfFin (hU_card b) v)
        (fun v _ ↦ Finset.orderEmbOfFin_mem (U_req b) (hU_card b) v)
        (fun _ _ _ _ h ↦ ((U_req b).orderEmbOfFin (hU_card b)).injective h)
        (fun i hi ↦ by
          have hir : i ∈ Set.range ((U_req b).orderEmbOfFin (hU_card b)) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          rcases hir with ⟨v, rfl⟩
          exact ⟨v, Finset.mem_univ v, rfl⟩)
        (fun v _ ↦ by rw [hπ_apply, hf_U b v]; rfl)).symm
  -- Competitive ratio bound
  have hceil_pos : 1 ≤ (n + k - 1) / k := by
    have : k ≤ n + k - 1 := by omega
    exact Nat.div_pos this (by omega)
  have hc_ge_one : 1 ≤ c ((n + k - 1) / k) :=
    (OnlineAlg.isCompetitive_iff.mpr ⟨hA, hb_nonneg, hA_bound⟩).one_le_ratio hceil_pos
  have hM_bound : matchingCost sM rM πM ≤ c ((n + k - 1) / k) * optimalCost sM rM := by
    rw [isOptimalMatching_iff_cost_eq.mp hπM_opt]
    have hnn := optimalCost_nonneg sM rM
    nlinarith
  have hU_bound : ∀ b : Fin k,
      matchingCost (sU b) (rU b) (πU b) ≤
        c ((n + k - 1) / k) * optimalCost (sU b) (rU b) + b_add := by
    intro b
    have h1 := hA_bound (sU b) (rU b) (hsU b)
    have hsz : (U_srv b).card ≤ (n + k - 1) / k :=
      le_trans (card_unmarkedServers_le_blockSize hk hkn adv b) (blockSize_le_ceil hk b)
    have hc_le : c (U_srv b).card ≤ c ((n + k - 1) / k) := hc_mono hsz
    have hnn := optimalCost_nonneg (sU b) (rU b)
    nlinarith
  have hsum_U : ∑ b : Fin k, matchingCost (sU b) (rU b) (πU b) ≤
      c ((n + k - 1) / k) * (∑ b : Fin k, optimalCost (sU b) (rU b)) + (k : ℝ) * b_add := by
    calc ∑ b : Fin k, matchingCost (sU b) (rU b) (πU b)
        ≤ ∑ b : Fin k, (c ((n + k - 1) / k) * optimalCost (sU b) (rU b) + b_add) :=
          Finset.sum_le_sum fun b _ ↦ hU_bound b
      _ = (∑ b : Fin k, c ((n + k - 1) / k) * optimalCost (sU b) (rU b)) +
          ∑ _b : Fin k, b_add := Finset.sum_add_distrib
      _ = c ((n + k - 1) / k) * (∑ b : Fin k, optimalCost (sU b) (rU b)) + (k : ℝ) * b_add := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpart := optimalCost_partition_eq hk hkn hN hs hs0 hsN r
  have htotal : matchingCost s rR π ≤ c ((n + k - 1) / k) * optimalCost s rR + (k : ℝ) * b_add := by
    rw [hcost_eq]
    have hpart' : optimalCost sM rM + ∑ b : Fin k, optimalCost (sU b) (rU b) = optimalCost s rR :=
      hpart
    linarith [hM_bound, hsum_U,
      show c ((n + k - 1) / k) * optimalCost sM rM +
          c ((n + k - 1) / k) * (∑ b : Fin k, optimalCost (sU b) (rU b)) =
        c ((n + k - 1) / k) * optimalCost s rR by rw [← mul_add, hpart']]
  have hpos_last : pos (Fin.last n) ≤ divideAdviceBits n k N := by
    dsimp [pos, L]
    split_ifs <;> omega
  exact ⟨φ, pos, π, hrun, htotal, hpos_last⟩

/-! ### Divisibility specialization, real-logarithm advice bound, and Corollary 6 -/

/-- Exact `c (n / k)` form of Theorem 5 (`main.tex:231-233`) when `k ∣ n`. -/
theorem theorem_divide_competitive_of_dvd
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k N : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n) (hN : 2 ≤ N)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    (r : Fin n → ℤ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmDivide A k N).HasRun s (fun i ↦ (r i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (r i : ℝ)) π ≤
        c (n / k) * optimalCost s (fun i ↦ (r i : ℝ)) + (k : ℝ) * b_add ∧
      pos (Fin.last n) ≤ divideAdviceBits n k N := by
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    theorem_divide_competitive_and_advice hcomp hc_mono hk hkn hN hs hs0 hsN r
  rw [ceil_div_eq_div_of_dvd hk hdvd] at hcost
  exact ⟨φ, pos, π, hrun, hcost, hadv⟩

/-- For every `m ≥ 2`, `(Nat.log 2 m : ℝ) ≤ Real.logb 2 m` and `1 ≤ Real.logb 2 m`. -/
theorem natLog_le_realLogb {m : ℕ} (hm : 2 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) ∧ (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
  have hlog1 : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) h2
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  exact ⟨hlog1, hlog2⟩

/-- Explicit `O(k (log N + log n))` real-logarithm upper bound on `divideAdviceBits n k N`:
for `2 ≤ n` and `2 ≤ N`, `divideAdviceBits n k N ≤ 11 * k * (log₂ N + log₂ n)`. -/
theorem divideAdviceBits_le_real_log {n k N : ℕ} (hn : 2 ≤ n) (hN : 2 ≤ N) :
    (divideAdviceBits n k N : ℝ) ≤
      11 * (k : ℝ) * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ)) := by
  obtain ⟨hlogN, h1N⟩ := natLog_le_realLogb hN
  obtain ⟨hlogn, h1n⟩ := natLog_le_realLogb hn
  have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrec : ((2 * bitWidth N + 5 * bitWidth n + 1 : ℕ) : ℝ) ≤
      11 * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ)) := by
    rw [bitWidth_eq N, bitWidth_eq n]
    push_cast
    linarith
  have hrec_nn : (0 : ℝ) ≤ ((2 * bitWidth N + 5 * bitWidth n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [divideAdviceBits_eq]
  push_cast
  calc ((k - 1 : ℕ) : ℝ) * (2 * (bitWidth N : ℝ) + 5 * (bitWidth n : ℝ) + 1)
      ≤ (k : ℝ) * (2 * (bitWidth N : ℝ) + 5 * (bitWidth n : ℝ) + 1) := by
        have hnn : (0 : ℝ) ≤ 2 * (bitWidth N : ℝ) + 5 * (bitWidth n : ℝ) + 1 := by
          exact_mod_cast Nat.zero_le (2 * bitWidth N + 5 * bitWidth n + 1)
        nlinarith
    _ ≤ (k : ℝ) * (11 * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ))) := by
        have hrec' : 2 * (bitWidth N : ℝ) + 5 * (bitWidth n : ℝ) + 1 ≤
            11 * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ)) := by
          simpa using hrec
        nlinarith
    _ = 11 * (k : ℝ) * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ)) := by ring

/-- Theorem 5 (`\label{main}`, `main.tex:231-233`) in explicit `O(k (log N + log n))` real-log
form. -/
theorem theorem_divide_real_log_advice
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k N : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hN : 2 ≤ N)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ (N : ℝ) - 1)
    (r : Fin n → ℤ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmDivide A k N).HasRun s (fun i ↦ (r i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (r i : ℝ)) π ≤
        c ((n + k - 1) / k) * optimalCost s (fun i ↦ (r i : ℝ)) + (k : ℝ) * b_add ∧
      (pos (Fin.last n) : ℝ) ≤
        11 * (k : ℝ) * (Real.logb 2 (N : ℝ) + Real.logb 2 (n : ℝ)) := by
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    theorem_divide_competitive_and_advice hcomp hc_mono hk hkn hN hs hs0 hsN r
  have hadvR : (pos (Fin.last n) : ℝ) ≤ (divideAdviceBits n k N : ℝ) := by exact_mod_cast hadv
  exact ⟨φ, pos, π, hrun, hcost, le_trans hadvR (divideAdviceBits_le_real_log hn hN)⟩

/-- Corollary 6 (`main.tex:253-255`): if `N = n ^ d` for a positive integer constant `d`, then
Algorithm `DIVIDE_k` is `c ⌈n/k⌉`-competitive and reads `O(k log n)` bits of advice (explicitly
at most `(4 * d + 11) * k * log₂ n`). -/
theorem corollary_divide_poly_N
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 1 ≤ d)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ ((n ^ d : ℕ) : ℝ) - 1)
    (r : Fin n → ℤ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmDivide A k (n ^ d)).HasRun s (fun i ↦ (r i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (r i : ℝ)) π ≤
        c ((n + k - 1) / k) * optimalCost s (fun i ↦ (r i : ℝ)) + (k : ℝ) * b_add ∧
      (pos (Fin.last n) : ℝ) ≤ (4 * (d : ℝ) + 11) * (k : ℝ) * Real.logb 2 (n : ℝ) := by
  have hN : 2 ≤ n ^ d := by
    calc 2 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ d := Nat.pow_le_pow_right (by omega) hd
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    theorem_divide_competitive_and_advice hcomp hc_mono hk hkn hN hs hs0 hsN r
  obtain ⟨hlogn, h1n⟩ := natLog_le_realLogb hn
  have hpow_lt : n ^ d < 2 ^ (d * bitWidth n) := by
    calc n ^ d < (2 ^ bitWidth n) ^ d :=
          Nat.pow_lt_pow_left (lt_two_pow_bitWidth le_rfl) (by omega)
      _ = 2 ^ (bitWidth n * d) := (pow_mul 2 (bitWidth n) d).symm
      _ = 2 ^ (d * bitWidth n) := by rw [mul_comm]
  have hlogN_le : bitWidth (n ^ d) ≤ d * bitWidth n := by
    have hlt : Nat.log 2 (n ^ d) < d * bitWidth n :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr hpow_lt
    rw [bitWidth_eq]
    omega
  have hadv_nat : divideAdviceBits n k (n ^ d) ≤ k * ((2 * d + 5) * bitWidth n + 1) := by
    rw [divideAdviceBits_eq]
    have h1 : k - 1 ≤ k := Nat.sub_le k 1
    have h2 : 2 * bitWidth (n ^ d) + 5 * bitWidth n + 1 ≤ (2 * d + 5) * bitWidth n + 1 := by
      have : 2 * bitWidth (n ^ d) ≤ 2 * (d * bitWidth n) := Nat.mul_le_mul_left 2 hlogN_le
      nlinarith
    exact Nat.mul_le_mul h1 h2
  have hadvR : (pos (Fin.last n) : ℝ) ≤ (4 * (d : ℝ) + 11) * (k : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 : (pos (Fin.last n) : ℝ) ≤
        (k : ℝ) * ((2 * (d : ℝ) + 5) * ((Nat.log 2 n : ℝ) + 1) + 1) := by
      have hcast : (pos (Fin.last n) : ℝ) ≤ ((k * ((2 * d + 5) * bitWidth n + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_trans hadv hadv_nat
      rw [bitWidth_eq] at hcast
      push_cast at hcast
      exact hcast
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h2 : (2 * (d : ℝ) + 5) * ((Nat.log 2 n : ℝ) + 1) + 1 ≤
        (4 * (d : ℝ) + 11) * Real.logb 2 (n : ℝ) := by
      nlinarith
    nlinarith
  exact ⟨φ, pos, π, hrun, hcost, hadvR⟩

/-- Exact `c (n / k)` form of Corollary 6 (`main.tex:253-255`) when `k ∣ n`. -/
theorem corollary_divide_poly_N_of_dvd
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n) (hd : 1 ≤ d)
    {s : Fin n → ℝ} (hs : Monotone s)
    (hs0 : 1 ≤ s ⟨0, by omega⟩) (hsN : s ⟨n - 1, by omega⟩ ≤ ((n ^ d : ℕ) : ℝ) - 1)
    (r : Fin n → ℤ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmDivide A k (n ^ d)).HasRun s (fun i ↦ (r i : ℝ)) φ pos π ∧
      matchingCost s (fun i ↦ (r i : ℝ)) π ≤
        c (n / k) * optimalCost s (fun i ↦ (r i : ℝ)) + (k : ℝ) * b_add ∧
      (pos (Fin.last n) : ℝ) ≤ (4 * (d : ℝ) + 11) * (k : ℝ) * Real.logb 2 (n : ℝ) := by
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    corollary_divide_poly_N hcomp hc_mono hn hk hkn hd hs hs0 hsN r
  rw [ceil_div_eq_div_of_dvd hk hdvd] at hcost
  exact ⟨φ, pos, π, hrun, hcost, hadv⟩

end Papers.arxiv_2408_11161
