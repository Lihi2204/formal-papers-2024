module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Savita Chaturvedi and Amit N. Kumar,
"Distribution of a Unified (k_1,k_2,...,k_m)-run", arXiv:2410.00571v1 (2024),
https://arxiv.org/abs/2410.00571. Original paper copyright (c) 2024 Savita Chaturvedi and
Amit N. Kumar, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
original authors is implied. See README.md. -/

public import Papers.arxiv_2410_00571.BlockGF

/-!
# Combinatorial Generating Function Identities for Word Runs

This module establishes the formal `PowerSeries ℝ` identities for `wordRightEndGFSeries`,
`wordRightEndCompGFSeries`, and `wordDoubleGFSeries` of unified `(ℓ, k)`-runs and general
upper-optional `(ℓ, kOpt)`-runs by decomposing words at trailing blocks and runs
(Section 2 of `arXiv:2410.00571v1`).

## Main declarations

* `Papers.«arxiv-2410.00571».wordRightEndGFSeries_add_comp_eq`: sum of right-end run and
  complement series.
* `Papers.«arxiv-2410.00571».wordRightEndGFSeries_unified_eq`,
  `Papers.«arxiv-2410.00571».wordRightEndGFSeries_eq`: rational `PowerSeries ℝ` formula for
  `wordRightEndGFSeries`.
* `Papers.«arxiv-2410.00571».wordRightEndCompGFSeries_unified_eq`,
  `Papers.«arxiv-2410.00571».wordRightEndCompGFSeries_eq`: rational `PowerSeries ℝ` formula for
  `wordRightEndCompGFSeries`.
* `Papers.«arxiv-2410.00571».wordDoubleGFSeries_unified_mul_den_eq`,
  `Papers.«arxiv-2410.00571».wordDoubleGFSeries_unified_eq`,
  `Papers.«arxiv-2410.00571».wordDoubleGFSeries_mul_den_eq`,
  `Papers.«arxiv-2410.00571».wordDoubleGFSeries_eq`: rational `PowerSeries ℝ` formula for
  `wordDoubleGFSeries` (`\label{11:th1}` / `\label{11:th2}`).

## Source correspondence

* Section 2 (`\label{11:sec2}`, `\label{11:th1}`, `\label{11:th2}` of `arXiv:2410.00571v1`).
-/

public section

namespace Papers.arxiv_2410_00571


private lemma constantCoeff_one_sub_C_mul_X_ne_zero' (p : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C p * PowerSeries.X) ≠ 0 := by
  simp

private lemma one_sub_C_mul_X_inv_eq' (p : ℝ) :
    (1 - PowerSeries.C p * PowerSeries.X)⁻¹ = PowerSeries.mk (fun n ↦ p ^ n) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (constantCoeff_one_sub_C_mul_X_ne_zero' p)]
  ext n
  have h1 : (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  nth_rw 1 [h1]
  rw [mul_comm (PowerSeries.mk _ * PowerSeries.C p), PowerSeries.coeff_X_pow_mul']
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_mul_C, pow_succ]

private lemma coeff_pow_mul_one_sub_inv' (p : ℝ) (d n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.C p * PowerSeries.X) ^ d * (1 - PowerSeries.C p * PowerSeries.X)⁻¹) =
      if d ≤ n then p ^ n else 0 := by
  rw [one_sub_C_mul_X_inv_eq', mul_pow, ← map_pow, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hdn
  · simp only [PowerSeries.coeff_mk, ← pow_add, Nat.add_sub_of_le hdn]
  · simp

private lemma inv_mul_inv_eq' {A B : PowerSeries ℝ}
    (hA : PowerSeries.constantCoeff A ≠ 0) (hB : PowerSeries.constantCoeff B ≠ 0) :
    A⁻¹ * B⁻¹ = (A * B)⁻¹ := by
  have hAB : PowerSeries.constantCoeff (A * B) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hA hB
  rw [PowerSeries.eq_inv_iff_mul_eq_one hAB]
  calc
    (A⁻¹ * B⁻¹) * (A * B) = (A⁻¹ * A) * (B⁻¹ * B) := by ring
    _ = 1 := by rw [PowerSeries.inv_mul_cancel A hA, PowerSeries.inv_mul_cancel B hB, mul_one]

private lemma wordDoubleGFSeries_one (m : ℕ) (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) :
    wordDoubleGFSeries m p ℓ kOpt 1 =
      (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X)⁻¹ := by
  rw [one_sub_C_mul_X_inv_eq']
  ext n
  simp [wordPGF_def, sum_wordsOfLength_prod_eq_pow]

/-- Sum of `wordRightEndGFSeries` and `wordRightEndCompGFSeries` equals the geometric series of
all nonempty words `((∑ i, p i) X) / (1 - (∑ i, p i) X)`. -/
theorem wordRightEndGFSeries_add_comp_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ) :
    wordRightEndGFSeries m p ℓ kOpt + wordRightEndCompGFSeries m p ℓ kOpt =
      (PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X) *
        (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X)⁻¹ := by
  ext n
  have h1 : PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X =
      (PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X) ^ 1 := (pow_one _).symm
  rw [map_add, coeff_wordRightEndGFSeries, coeff_wordRightEndCompGFSeries]
  nth_rw 1 [h1]
  rw [coeff_pow_mul_one_sub_inv']
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : wordsOfLength m 0 = {[]} := by ext u; simp
    rw [h0, Finset.filter_singleton]
    simp [rightEndGeneralRun_nil hm]
  · simp only [hn0, ↓reduceIte, Nat.one_le_iff_ne_zero.mpr hn0]
    rw [← sum_wordsOfLength_prod_eq_pow m n p]
    exact Finset.sum_filter_add_sum_filter_not (wordsOfLength m n)
      (fun u ↦ rightEndGeneralRun m ℓ kOpt u = true) (fun u ↦ (u.map p).prod)

private lemma mk_sum_words_eq_mul {m : ℕ} (P Q R : List (Fin m) → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (wt₁ wt₂ wt : List (Fin m) → ℝ)
    (split : List (Fin m) → List (Fin m) × List (Fin m))
    (hR : ∀ u, R u → P (split u).1 ∧ Q (split u).2 ∧ (split u).1 ++ (split u).2 = u)
    (hPQ : ∀ u₁ u₂, P u₁ → Q u₂ →
      R (u₁ ++ u₂) ∧ split (u₁ ++ u₂) = (u₁, u₂) ∧ wt (u₁ ++ u₂) = wt₁ u₁ * wt₂ u₂) :
    (PowerSeries.mk fun n ↦ ∑ u ∈ (wordsOfLength m n).filter R, wt u) =
      (PowerSeries.mk fun n ↦ ∑ u₁ ∈ (wordsOfLength m n).filter P, wt₁ u₁) *
        (PowerSeries.mk fun n ↦ ∑ u₂ ∈ (wordsOfLength m n).filter Q, wt₂ u₂) := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hprod : ∀ ab : ℕ × ℕ,
      (PowerSeries.coeff ab.1
          (PowerSeries.mk fun k ↦ ∑ u₁ ∈ (wordsOfLength m k).filter P, wt₁ u₁)) *
        (PowerSeries.coeff ab.2
          (PowerSeries.mk fun k ↦ ∑ u₂ ∈ (wordsOfLength m k).filter Q, wt₂ u₂)) =
      ∑ uv ∈ ((wordsOfLength m ab.1).filter P) ×ˢ ((wordsOfLength m ab.2).filter Q),
        wt₁ uv.1 * wt₂ uv.2 := fun ab ↦ by
    simp only [PowerSeries.coeff_mk, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [hprod]
  rw [← Finset.sum_sigma (Finset.antidiagonal n)
    (fun x ↦ ((wordsOfLength m x.1).filter P) ×ˢ ((wordsOfLength m x.2).filter Q))
    (fun x ↦ wt₁ x.2.1 * wt₂ x.2.2)]
  symm
  refine Finset.sum_bij (fun x _ ↦ x.2.1 ++ x.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, u₁, u₂⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength_iff] at hx ⊢
    exact ⟨by rw [List.length_append, hx.2.1.1, hx.2.2.1, hx.1], (hPQ u₁ u₂ hx.2.1.2 hx.2.2.2).1⟩
  · rintro ⟨⟨a₁, b₁⟩, u₁, u₂⟩ hx ⟨⟨a₂, b₂⟩, v₁, v₂⟩ hy heq
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength_iff] at hx hy
    have hsp : (u₁, u₂) = (v₁, v₂) := by
      rw [← (hPQ u₁ u₂ hx.2.1.2 hx.2.2.2).2.1, heq, (hPQ v₁ v₂ hy.2.1.2 hy.2.2.2).2.1]
    rcases Prod.mk.inj hsp with ⟨rfl, rfl⟩
    have ha : a₁ = a₂ := hx.2.1.1.symm.trans hy.2.1.1
    have hb : b₁ = b₂ := hx.2.2.1.symm.trans hy.2.2.1
    subst ha hb; rfl
  · intro u hu
    simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hu
    obtain ⟨hP, hQ, happ⟩ := hR u hu.2
    refine ⟨⟨((split u).1.length, (split u).2.length), (split u).1, (split u).2⟩, ?_, happ⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter, mem_wordsOfLength_iff]
    exact ⟨by rw [← List.length_append, happ, hu.1], ⟨trivial, hP⟩, ⟨trivial, hQ⟩⟩
  · rintro ⟨⟨a, b⟩, u₁, u₂⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_filter] at hx
    exact (hPQ u₁ u₂ hx.2.1.2 hx.2.2.2).2.2.symm

private def trailLast {q : ℕ} : List (Fin (q + 1)) → List (Fin (q + 1)) × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let vr := trailLast xs
    if vr.1 = [] ∧ x = Fin.last q then ([], vr.2 + 1) else (x :: vr.1, vr.2)

private lemma trailLast_spec {q : ℕ} :
    ∀ u : List (Fin (q + 1)),
      (trailLast u).1 ++ List.replicate (trailLast u).2 (Fin.last q) = u ∧
        (trailLast u).1.getLast? ≠ some (Fin.last q)
  | [] => by simp [trailLast]
  | x :: xs => by
    obtain ⟨happ, hlast⟩ := trailLast_spec xs
    simp only [trailLast]
    by_cases hcond : (trailLast xs).1 = [] ∧ x = Fin.last q
    · rcases hcond with ⟨hnil, rfl⟩
      rw [hnil, List.nil_append] at happ
      simp [hnil, List.replicate_succ, happ]
    · simp only [hcond, ↓reduceIte, List.cons_append]
      refine ⟨congrArg (x :: ·) happ, ?_⟩
      cases hvr : (trailLast xs).1 with
      | nil =>
        have hx : x ≠ Fin.last q := fun hx ↦ hcond ⟨hvr, hx⟩
        simp [hx]
      | cons y ys =>
        rw [hvr] at hlast
        simpa using hlast

private lemma trailLast_replicate {q : ℕ} :
    ∀ r : ℕ, trailLast (List.replicate r (Fin.last q)) = ([], r)
  | 0 => rfl
  | r + 1 => by simp [List.replicate_succ, trailLast, trailLast_replicate r]

private lemma trailLast_append_replicate {q : ℕ} :
    ∀ {v : List (Fin (q + 1))}, v.getLast? ≠ some (Fin.last q) → ∀ r : ℕ,
      trailLast (v ++ List.replicate r (Fin.last q)) = (v, r)
  | [], _, r => trailLast_replicate r
  | [x], hlast, r => by
    have hx : x ≠ Fin.last q := by simpa using hlast
    simp [trailLast, trailLast_replicate r, hx]
  | x :: y :: ys, hlast, r => by
    have hlast' : (y :: ys).getLast? ≠ some (Fin.last q) := by simpa using hlast
    rw [List.cons_append, trailLast, trailLast_append_replicate hlast' r]
    simp

private def splitAtLast {q : ℕ} : List (Fin (q + 1)) → List (Fin (q + 1)) × List (Fin q)
  | [] => ([], [])
  | x :: xs =>
    let zw := splitAtLast xs
    if zw.1 = [] then
      if hx : x = Fin.last q then ([Fin.last q], zw.2)
      else ([], ⟨x.1, by have := x.isLt; have : x.1 ≠ q := fun h ↦ hx (Fin.ext h); omega⟩ :: zw.2)
    else (x :: zw.1, zw.2)

private lemma splitAtLast_spec {q : ℕ} :
    ∀ v : List (Fin (q + 1)),
      (splitAtLast v).1 ++ (splitAtLast v).2.map Fin.castSucc = v ∧
        ((splitAtLast v).1 = [] ∨ (splitAtLast v).1.getLast? = some (Fin.last q))
  | [] => by simp [splitAtLast]
  | x :: xs => by
    obtain ⟨happ, hlast⟩ := splitAtLast_spec xs
    simp only [splitAtLast]
    by_cases hnil : (splitAtLast xs).1 = []
    · rw [hnil, List.nil_append] at happ
      simp only [hnil, ↓reduceIte]
      by_cases hx : x = Fin.last q
      · subst hx; simp [happ]
      · simp only [hx, ↓reduceDIte, List.nil_append, List.map_cons]
        refine ⟨?_, Or.inl trivial⟩
        rw [happ]
        congr 1
    · simp only [hnil, ↓reduceIte, List.cons_append]
      rcases hlast with h0 | hlast
      · exact absurd h0 hnil
      · refine ⟨congrArg (x :: ·) happ, Or.inr ?_⟩
        cases hz : (splitAtLast xs).1 with
        | nil => exact absurd hz hnil
        | cons y ys => rw [hz] at hlast; simpa using hlast

private lemma splitAtLast_map_castSucc {q : ℕ} :
    ∀ w : List (Fin q), splitAtLast (w.map Fin.castSucc) = ([], w)
  | [] => rfl
  | a :: ws => by
    rw [List.map_cons, splitAtLast, splitAtLast_map_castSucc ws]
    simp [Fin.castSucc_ne_last]

private lemma splitAtLast_append_map_castSucc {q : ℕ} :
    ∀ {z : List (Fin (q + 1))}, (z = [] ∨ z.getLast? = some (Fin.last q)) →
      ∀ w : List (Fin q), splitAtLast (z ++ w.map Fin.castSucc) = (z, w)
  | [], _, w => splitAtLast_map_castSucc w
  | [x], hz, w => by
    have hx : x = Fin.last q := by simpa using hz
    subst hx
    rw [List.singleton_append, splitAtLast, splitAtLast_map_castSucc w]
    simp
  | x :: y :: ys, hz, w => by
    have hz' : y :: ys = [] ∨ (y :: ys).getLast? = some (Fin.last q) := Or.inr (by simpa using hz)
    rw [List.cons_append, splitAtLast, splitAtLast_append_map_castSucc hz' w]
    simp

private def blockWindowCount (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) : ℕ :=
  ((List.range bs.length).filter fun b ↦
    decide (b + m ≤ bs.length) && isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m)).length

private lemma length_filter_range_eq_card (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length = ((Finset.range n).filter (fun b ↦ f b = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases hf : f n <;> simp [hf, add_comm]

private lemma blockWindowCount_eq_card (m : ℕ) (ℓ : Fin m → ℕ) (kOpt : Fin m → Option ℕ)
    (bs : List (Fin m × ℕ)) :
    blockWindowCount m ℓ kOpt bs =
      ((Finset.range bs.length).filter fun b ↦
        b + m ≤ bs.length ∧ isGeneralRunWindow m ℓ kOpt ((bs.drop b).take m) = true).card := by
  rw [blockWindowCount, length_filter_range_eq_card]
  congr 1

private lemma blockWindowCount_append_ne_last {q : ℕ} (ℓ : Fin (q + 1) → ℕ)
    (kOpt : Fin (q + 1) → Option ℕ) (bs : List (Fin (q + 1) × ℕ)) {c : Fin (q + 1)}
    (hc : c ≠ Fin.last q) (s : ℕ) :
    blockWindowCount (q + 1) ℓ kOpt (bs ++ [(c, s)]) = blockWindowCount (q + 1) ℓ kOpt bs := by
  rw [blockWindowCount_eq_card, blockWindowCount_eq_card]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  refine ⟨fun ⟨hb1, hb2, hwin⟩ ↦ ?_, fun ⟨hb1, hb2, hwin⟩ ↦ ?_⟩
  · by_cases hle : b + (q + 1) ≤ bs.length
    · refine ⟨by omega, hle, ?_⟩
      have hdrop : (bs ++ [(c, s)]).drop b = bs.drop b ++ [(c, s)] :=
        List.drop_append_of_le_length (by omega)
      have htake : ((bs.drop b ++ [(c, s)]).take (q + 1)) = (bs.drop b).take (q + 1) :=
        List.take_append_of_le_length (by simp; omega)
      rwa [hdrop, htake] at hwin
    · exfalso
      have hbq : b + q = bs.length := by omega
      rcases (isGeneralRunWindow_eq_true_iff.mp hwin).2 (Fin.last q) with ⟨r, hr, -⟩
      simp only [Fin.val_last, List.getElem?_take_of_lt (Nat.lt_succ_self q),
        List.getElem?_drop, hbq, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact hc hr.1
  · refine ⟨by omega, by omega, ?_⟩
    have hdrop : (bs ++ [(c, s)]).drop b = bs.drop b ++ [(c, s)] :=
      List.drop_append_of_le_length (by omega)
    have htake : ((bs.drop b ++ [(c, s)]).take (q + 1)) = (bs.drop b).take (q + 1) :=
      List.take_append_of_le_length (by simp; omega)
    rwa [hdrop, htake]

private lemma generalRunWordCount_append_ne_last {q : ℕ} (ℓ : Fin (q + 1) → ℕ)
    (kOpt : Fin (q + 1) → Option ℕ) (u : List (Fin (q + 1))) {c : Fin (q + 1)}
    (hc : c ≠ Fin.last q) :
    generalRunWordCount (q + 1) ℓ kOpt (u ++ [c]) = generalRunWordCount (q + 1) ℓ kOpt u := by
  rw [generalRunWordCount_def, generalRunWordCount_def]
  change blockWindowCount (q + 1) ℓ kOpt (runBlocks (u ++ [c])) =
    blockWindowCount (q + 1) ℓ kOpt (runBlocks u)
  by_cases hlast : u.getLast? = some c
  · have hne : runBlocks u ≠ [] := by
      intro hnil; rw [runBlocks_eq_nil_iff] at hnil; simp [hnil] at hlast
    set bs_init := (runBlocks u).dropLast
    set p_last := (runBlocks u).getLast hne
    have hbs_u : runBlocks u = bs_init ++ [p_last] := (List.dropLast_append_getLast hne).symm
    have hp_fst : p_last.1 = c := by
      have hget := getLast?_map_fst_runBlocks u
      rw [List.getLast?_eq_some_getLast hne, Option.map_some, hlast, Option.some.injEq] at hget
      exact hget
    have hp_eq : p_last = (c, p_last.2) := Prod.ext hp_fst rfl
    have hrb_uc : runBlocks (u ++ [c]) = bs_init ++ [(c, p_last.2 + 1)] := by
      symm
      refine eq_runBlocks_of_isChain_pos ?_ ?_ ?_
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact pos_snd_of_mem_runBlocks (List.mem_of_mem_dropLast hp)
        · rw [List.mem_singleton] at hp; subst hp; omega
      · have hmap : (bs_init ++ [(c, p_last.2 + 1)]).map Prod.fst =
            (runBlocks u).map Prod.fst := by
          rw [hbs_u, hp_eq, List.map_append, List.map_append]; rfl
        rw [← List.isChain_map Prod.fst, hmap, List.isChain_map]
        exact isChain_ne_fst_runBlocks u
      · rw [List.flatMap_append, List.flatMap_singleton, List.replicate_succ',
          ← List.append_assoc]
        have hflat_u := flatMap_runBlocks u
        rw [hbs_u, hp_eq, List.flatMap_append, List.flatMap_singleton] at hflat_u
        rw [hflat_u]
    rw [hrb_uc, hbs_u, hp_eq, blockWindowCount_append_ne_last _ _ _ hc,
      blockWindowCount_append_ne_last _ _ _ hc]
  · have hrb : runBlocks (u ++ [c]) = runBlocks u ++ [(c, 1)] :=
      runBlocks_append_replicate le_rfl (fun x hx hxc ↦ hlast (hxc ▸ hx))
    rw [hrb, blockWindowCount_append_ne_last _ _ _ hc]

private lemma generalRunWordCount_append_map_castSucc {q : ℕ} (ℓ : Fin (q + 1) → ℕ)
    (kOpt : Fin (q + 1) → Option ℕ) (z : List (Fin (q + 1))) :
    ∀ w : List (Fin q),
      generalRunWordCount (q + 1) ℓ kOpt (z ++ w.map Fin.castSucc) =
        generalRunWordCount (q + 1) ℓ kOpt z
  | [] => by simp
  | a :: ws => by
    rw [show z ++ (a :: ws).map Fin.castSucc =
        (z ++ [Fin.castSucc a]) ++ ws.map Fin.castSucc by simp,
      generalRunWordCount_append_map_castSucc ℓ kOpt (z ++ [Fin.castSucc a]) ws,
      generalRunWordCount_append_ne_last ℓ kOpt z (Fin.castSucc_ne_last a)]

private lemma rightEndGeneralRun_of_getLast?_ne_last {q : ℕ} (ℓ : Fin (q + 1) → ℕ)
    (kOpt : Fin (q + 1) → Option ℕ) {v : List (Fin (q + 1))}
    (hv : v.getLast? ≠ some (Fin.last q)) :
    rightEndGeneralRun (q + 1) ℓ kOpt v = false := by
  by_contra htrue
  rw [Bool.not_eq_false, rightEndGeneralRun_def, Bool.and_eq_true, decide_eq_true_eq] at htrue
  rcases (isGeneralRunWindow_eq_true_iff.mp htrue.2).2 (Fin.last q) with ⟨r, hr, -⟩
  simp only [Fin.val_last, List.getElem?_drop,
    show (runBlocks v).length - (q + 1) + q = (runBlocks v).length - 1 by omega] at hr
  rw [← List.getLast?_eq_getElem?] at hr
  have hmap := getLast?_map_fst_runBlocks v
  rw [hr, Option.map_some] at hmap
  exact hv hmap.symm

private lemma generalRunWordCount_append_replicate_last {q : ℕ} (hq : 1 ≤ q)
    (ℓ : Fin (q + 1) → ℕ) (kOpt : Fin (q + 1) → Option ℕ) {v : List (Fin (q + 1))}
    (hv : v.getLast? ≠ some (Fin.last q)) (r : ℕ) :
    generalRunWordCount (q + 1) ℓ kOpt (v ++ List.replicate r (Fin.last q)) =
      generalRunWordCount (q + 1) ℓ kOpt v +
        if rightEndGeneralRun (q + 1) ℓ kOpt (v ++ List.replicate r (Fin.last q)) = true
        then 1 else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [rightEndGeneralRun_of_getLast?_ne_last ℓ kOpt hv]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hrb : runBlocks (v ++ List.replicate r (Fin.last q)) =
        runBlocks v ++ [(Fin.last q, r)] :=
      runBlocks_append_replicate hr1 (fun x hx hxl ↦ hv (hxl ▸ hx))
    nth_rw 1 [generalRunWordCount_def]
    nth_rw 1 [generalRunWordCount_def]
    change blockWindowCount (q + 1) ℓ kOpt (runBlocks (v ++ List.replicate r (Fin.last q))) =
      blockWindowCount (q + 1) ℓ kOpt (runBlocks v) + _
    rw [rightEndGeneralRun_def, hrb, blockWindowCount_eq_card, blockWindowCount_eq_card]
    set bs := runBlocks v
    set S₁ := (Finset.range bs.length).filter fun b ↦
      b + (q + 1) ≤ bs.length ∧ isGeneralRunWindow (q + 1) ℓ kOpt ((bs.drop b).take (q + 1)) = true
    set S₂ := (Finset.range (bs ++ [(Fin.last q, r)]).length).filter fun b ↦
      b + (q + 1) ≤ (bs ++ [(Fin.last q, r)]).length ∧
        isGeneralRunWindow (q + 1) ℓ kOpt (((bs ++ [(Fin.last q, r)]).drop b).take (q + 1)) = true
    by_cases hqlen : q ≤ bs.length
    · have hterm_eq : (((bs ++ [(Fin.last q, r)]).drop (bs.length - q)).take (q + 1)) =
          (bs ++ [(Fin.last q, r)]).drop ((bs ++ [(Fin.last q, r)]).length - (q + 1)) := by
        rw [List.length_append, List.length_singleton,
          show bs.length + 1 - (q + 1) = bs.length - q by omega, List.take_of_length_le]
        simp; omega
      have hdec : decide (q + 1 ≤ (bs ++ [(Fin.last q, r)]).length) = true := by simp; omega
      rw [hdec, Bool.true_and, ← hterm_eq]
      have hnot_mem : bs.length - q ∉ S₁ := by simp [S₁]; omega
      by_cases hwin_end : isGeneralRunWindow (q + 1) ℓ kOpt
          (((bs ++ [(Fin.last q, r)]).drop (bs.length - q)).take (q + 1)) = true
      · simp only [hwin_end, ↓reduceIte]
        have hS : S₂ = insert (bs.length - q) S₁ := by
          ext b
          simp only [S₂, S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            List.length_append, List.length_singleton]
          by_cases hbe : b = bs.length - q
          · subst hbe; simp [show bs.length - q < bs.length + 1 by omega,
              show bs.length - q + (q + 1) ≤ bs.length + 1 by omega, hwin_end]
          · simp only [hbe, false_or]
            refine ⟨fun ⟨hb1, hb2, hw⟩ ↦ ?_, fun ⟨hb1, hb2, hw⟩ ↦ ?_⟩
            · have hle : b + (q + 1) ≤ bs.length := by omega
              rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp; omega)] at hw
              exact ⟨by omega, hle, hw⟩
            · rw [List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp; omega)]
              exact ⟨by omega, by omega, hw⟩
        rw [hS, Finset.card_insert_of_notMem hnot_mem]
      · rw [ite_eq_right hwin_end, add_zero]
        congr 1; ext b
        simp only [S₂, S₁, Finset.mem_filter, Finset.mem_range, List.length_append,
          List.length_singleton]
        refine ⟨fun ⟨hb1, hb2, hw⟩ ↦ ?_, fun ⟨hb1, hb2, hw⟩ ↦ ?_⟩
        · by_cases hbe : b = bs.length - q
          · subst hbe; exact absurd hw hwin_end
          · have hle : b + (q + 1) ≤ bs.length := by omega
            rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by simp; omega)] at hw
            exact ⟨by omega, hle, hw⟩
        · rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)]
          exact ⟨by omega, by omega, hw⟩
    · have hS₁ : S₁ = ∅ := by ext b; simp [S₁]; omega
      have hS₂ : S₂ = ∅ := by ext b; simp [S₂]; omega
      have hdec : decide (q + 1 ≤ (bs ++ [(Fin.last q, r)]).length) = false := by simp; omega
      rw [hdec, Bool.false_and]
      simp [hS₁, hS₂]

private lemma rightEndGeneralRun_append_replicate_last {q : ℕ} (hq : 1 ≤ q)
    {ℓ : Fin (q + 1) → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (kOpt : Fin (q + 1) → Option ℕ)
    {v : List (Fin (q + 1))} (hv : v.getLast? ≠ some (Fin.last q)) (r : ℕ) :
    rightEndGeneralRun (q + 1) ℓ kOpt (v ++ List.replicate r (Fin.last q)) =
      (rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast v).2 &&
        inRunBounds (ℓ (Fin.last q)) (kOpt (Fin.last q)) r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have hb0 : inRunBounds (ℓ (Fin.last q)) (kOpt (Fin.last q)) 0 = false := by
      have := hℓ (Fin.last q); simp [inRunBounds_def]; omega
    simp [rightEndGeneralRun_of_getLast?_ne_last ℓ kOpt hv, hb0]
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    obtain ⟨happ_v, hz_last⟩ := splitAtLast_spec v
    set z := (splitAtLast v).1
    set w := (splitAtLast v).2
    have hrb_u : runBlocks (v ++ List.replicate r (Fin.last q)) =
        runBlocks v ++ [(Fin.last q, r)] :=
      runBlocks_append_replicate hr1 (fun x hx hxl ↦ hv (hxl ▸ hx))
    by_cases hw_nil : w = []
    · have hz_nil : z = [] := by
        rcases hz_last with h0 | hlast
        · exact h0
        · exfalso; rw [← happ_v, hw_nil, List.map_nil, List.append_nil] at hv; exact hv hlast
      have hv_nil : v = [] := by rw [← happ_v, hz_nil, hw_nil]; rfl
      rw [hv_nil] at hrb_u
      rw [hv_nil, hw_nil, rightEndGeneralRun_nil hq, rightEndGeneralRun_def, hrb_u]
      simp [show ¬ q + 1 ≤ 1 by omega]
    · have hrb_v : runBlocks v =
          runBlocks z ++ (runBlocks w).map (fun p ↦ (Fin.castSucc p.1, p.2)) := by
        rw [← happ_v]
        rcases hz_last with hz0 | hz_some
        · rw [hz0]; simp [runBlocks_map_of_injective (Fin.castSucc_injective q)]
        · rw [runBlocks_append_of_ne, runBlocks_map_of_injective (Fin.castSucc_injective q)]
          intro x y hx hy
          rw [hz_some, Option.some.injEq] at hx; subst hx
          cases hw_c : w with
          | nil => exact absurd hw_c hw_nil
          | cons a ws =>
            rw [hw_c, List.map_cons, List.head?_cons, Option.some.injEq] at hy
            subst hy; exact (Fin.castSucc_ne_last a).symm
      set bz := runBlocks z
      set bw := (runBlocks w).map (fun p ↦ (Fin.castSucc p.1, p.2))
      have hbw_len : bw.length = (runBlocks w).length := List.length_map _
      rw [rightEndGeneralRun_def, hrb_u, hrb_v, rightEndGeneralRun_def]
      by_cases hqw : q ≤ (runBlocks w).length
      · have hdec1 : decide (q + 1 ≤ (bz ++ bw ++ [(Fin.last q, r)]).length) = true := by
          simp [hbw_len]; omega
        have hdec2 : decide (q ≤ (runBlocks w).length) = true := decide_eq_true hqw
        rw [hdec1, hdec2, Bool.true_and, Bool.true_and]
        have hdrop_eq : (bz ++ bw ++ [(Fin.last q, r)]).drop
            ((bz ++ bw ++ [(Fin.last q, r)]).length - (q + 1)) =
            ((runBlocks w).drop ((runBlocks w).length - q)).map
              (fun p ↦ (Fin.castSucc p.1, p.2)) ++ [(Fin.last q, r)] := by
          have hlen_tot : (bz ++ bw ++ [(Fin.last q, r)]).length - (q + 1) =
              bz.length + ((runBlocks w).length - q) := by simp [hbw_len]; omega
          rw [hlen_tot, List.append_assoc, ← List.drop_drop, List.drop_left,
            List.drop_append_of_le_length (by omega), ← List.map_drop]
        rw [hdrop_eq, Bool.eq_iff_iff, Bool.and_eq_true, isGeneralRunWindow_eq_true_iff,
          isGeneralRunWindow_eq_true_iff]
        set sw := (runBlocks w).drop ((runBlocks w).length - q)
        have hsw_len : sw.length = q := by simp [sw]; omega
        refine ⟨fun ⟨_, hall⟩ ↦ ⟨⟨hsw_len, fun i ↦ ?_⟩, ?_⟩,
          fun ⟨⟨_, hall⟩, hbr⟩ ↦ ⟨by simp [hsw_len], fun j ↦ ?_⟩⟩
        · rcases hall (Fin.castSucc i) with ⟨ri, hri, hbi⟩
          rw [Fin.val_castSucc, List.getElem?_append_left (by simp [hsw_len, i.isLt]),
            List.getElem?_map] at hri
          cases hget : sw[i.1]? with
          | none => simp [hget] at hri
          | some p =>
            rcases p with ⟨p1, p2⟩
            simp only [hget, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              Fin.castSucc_inj] at hri
            rcases hri with ⟨rfl, rfl⟩
            exact ⟨p2, rfl, hbi⟩
        · rcases hall (Fin.last q) with ⟨rl, hrl, hbl⟩
          rw [Fin.val_last, List.getElem?_append_right (by simp [hsw_len])] at hrl
          simp only [List.length_map, hsw_len, Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hrl
          exact hrl.2 ▸ hbl
        · refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · refine ⟨r, ?_, hbr⟩
            simp [hsw_len]
          · rcases hall i with ⟨ri, hri, hbi⟩
            refine ⟨ri, ?_, hbi⟩
            rw [Fin.val_castSucc, List.getElem?_append_left (by simp [hsw_len, i.isLt]),
              List.getElem?_map, hri]; rfl
      · have hdec2 : decide (q ≤ (runBlocks w).length) = false := decide_eq_false hqw
        rw [hdec2, Bool.false_and, Bool.false_and, Bool.and_eq_false_iff]
        by_cases htot : q + 1 ≤ (bz ++ bw ++ [(Fin.last q, r)]).length
        · right
          rw [Bool.eq_false_iff]
          intro hwin
          have hlen_u : (bz ++ bw ++ [(Fin.last q, r)]).length =
              bz.length + (runBlocks w).length + 1 := by simp [hbw_len]; omega
          have hbz_pos : 1 ≤ bz.length := by omega
          have hz_ne : z ≠ [] := by
            intro hnil; simp [bz, hnil] at hbz_pos
          have hz_get : z.getLast? = some (Fin.last q) := hz_last.resolve_left hz_ne
          let i₀ : Fin (q + 1) := ⟨q - bw.length - 1, by omega⟩
          rcases (isGeneralRunWindow_eq_true_iff.mp hwin).2 i₀ with ⟨s, hs, -⟩
          have hidx : (bz ++ bw ++ [(Fin.last q, r)]).length - (q + 1) + i₀.1 =
              bz.length - 1 := by rw [hlen_u]; simp [i₀, hbw_len]; omega
          have hlt1 : bz.length - 1 < (bz ++ bw).length := by
            rw [List.length_append]; omega
          rw [List.getElem?_drop, hidx, List.getElem?_append_left hlt1,
            List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?] at hs
          have hmap := getLast?_map_fst_runBlocks z
          rw [hs, Option.map_some, hz_get, Option.some.injEq] at hmap
          have hval : i₀.1 = q := congrArg Fin.val hmap
          simp [i₀] at hval; omega
        · exact Or.inl (decide_eq_false htot)

private lemma wordsOfLength_one (n : ℕ) :
    wordsOfLength 1 n = {List.replicate n 0} := by
  ext u
  simp only [mem_wordsOfLength_iff, Finset.mem_singleton]
  refine ⟨fun hu ↦ List.ext_getElem (by simp [hu]) fun _ _ _ ↦ Subsingleton.elim _ _,
    fun hu ↦ by simp [hu]⟩

private lemma wordRightEndGFSeries_unified_one (p : Fin 1 → ℝ) {ℓ k : Fin 1 → ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) :
    wordRightEndGFSeries 1 p ℓ (fun i ↦ some (k i)) =
      (runProdPoly 1 p ℓ k).toPowerSeries * (rightEndDenPoly 1 p).toPowerSeries⁻¹ := by
  have hden : (rightEndDenPoly 1 p).toPowerSeries =
      1 - PowerSeries.C (p 0) * PowerSeries.X := by
    have hfilt : (Finset.univ.filter (fun i : Fin 1 ↦ 1 ≤ i.1)) = ∅ := by
      ext i; simp [Fin.eq_zero i]
    rw [rightEndDenPoly_def, hfilt, Finset.prod_empty, mul_one, Fin.sum_univ_one]
    push_cast; rfl
  have hnum : (runProdPoly 1 p ℓ k).toPowerSeries =
      (blockDiffPoly (p 0) (ℓ 0) (k 0)).toPowerSeries := by
    rw [runProdPoly_def, Fin.prod_univ_one]
  rw [hden, hnum, ← blockGF3_def]
  ext n
  rw [coeff_wordRightEndGFSeries, wordsOfLength_one, Finset.filter_singleton,
    coeff_blockGF3 (p 0) (hℓk 0) n]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hℓ0 : ¬ ℓ 0 ≤ 0 := by have := hℓ 0; omega
    simp [rightEndGeneralRun_nil le_rfl, hℓ0]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hrb : runBlocks (List.replicate n (0 : Fin 1)) = [(0, n)] := runBlocks_replicate hn1
    have hrw : rightEndGeneralRun 1 ℓ (fun i ↦ some (k i)) (List.replicate n 0) =
        decide (ℓ 0 ≤ n ∧ n ≤ k 0) := by
      rw [rightEndGeneralRun_def, hrb]
      simp only [List.length_singleton, le_rfl, decide_true, Nat.sub_self, List.drop_zero,
        Bool.true_and]
      rw [Bool.eq_iff_iff, isGeneralRunWindow_eq_true_iff, decide_eq_true_eq]
      simp only [List.length_singleton, true_and]
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ q ↦ ?_⟩
      · rcases h 0 with ⟨r, hr, hb⟩
        simp only [Fin.val_zero, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
          inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq] at hr hb
        exact hr.2 ▸ hb
      · rw [Fin.eq_zero q]
        exact ⟨n, rfl, by simp [h1, h2]⟩
    rw [hrw]
    by_cases hb : ℓ 0 ≤ n ∧ n ≤ k 0 <;> simp [hb]

private lemma filter_wordsOfLength_all_eq {m n : ℕ} (c : Fin m) :
    (wordsOfLength m n).filter (fun y ↦ ∀ x ∈ y, x = c) = {List.replicate n c} := by
  ext y
  simp only [Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_singleton, List.eq_replicate_iff]

private lemma series_all_last {q : ℕ} (p : Fin (q + 1) → ℝ) :
    (PowerSeries.mk fun n ↦
      ∑ y ∈ (wordsOfLength (q + 1) n).filter (fun y ↦ ∀ x ∈ y, x = Fin.last q),
        (y.map p).prod) =
      (1 - PowerSeries.C (p (Fin.last q)) * PowerSeries.X)⁻¹ := by
  rw [one_sub_C_mul_X_inv_eq']
  ext n
  simp [filter_wordsOfLength_all_eq]

private lemma series_bounded_last {q : ℕ} (p : Fin (q + 1) → ℝ) {ℓm km : ℕ} (hℓk : ℓm ≤ km) :
    (PowerSeries.mk fun n ↦
      ∑ y ∈ (wordsOfLength (q + 1) n).filter
          (fun y ↦ (∀ x ∈ y, x = Fin.last q) ∧ ℓm ≤ y.length ∧ y.length ≤ km),
        (y.map p).prod) =
      blockGF3 (p (Fin.last q)) ℓm km := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_blockGF3 (p (Fin.last q)) hℓk n]
  by_cases hnk : ℓm ≤ n ∧ n ≤ km
  · have hfilt : (wordsOfLength (q + 1) n).filter
        (fun y ↦ (∀ x ∈ y, x = Fin.last q) ∧ ℓm ≤ y.length ∧ y.length ≤ km) =
        {List.replicate n (Fin.last q)} := by
      ext y
      simp only [Finset.mem_filter, mem_wordsOfLength_iff, Finset.mem_singleton,
        List.eq_replicate_iff]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1 ▸ hnk⟩⟩
    simp [hnk, hfilt]
  · rw [ite_eq_right hnk, Finset.sum_eq_zero]
    intro y hy
    simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hy
    exact absurd (hy.1 ▸ hy.2.2) hnk

private lemma series_castSucc_rightEnd {q : ℕ} (p : Fin (q + 1) → ℝ) (ℓ : Fin (q + 1) → ℕ)
    (kOpt : Fin (q + 1) → Option ℕ) :
    (PowerSeries.mk fun n ↦
      ∑ y ∈ (wordsOfLength (q + 1) n).filter (fun y ↦
          (∀ x ∈ y, x ≠ Fin.last q) ∧
            rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast y).2 = true),
        (y.map p).prod) =
      wordRightEndGFSeries q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) := by
  ext n
  rw [PowerSeries.coeff_mk, coeff_wordRightEndGFSeries]
  symm
  refine Finset.sum_bij (fun w _ ↦ w.map Fin.castSucc) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hw ⊢
    refine ⟨by simp [hw.1], ⟨?_, by rw [splitAtLast_map_castSucc]; exact hw.2⟩⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Fin.castSucc_ne_last a
  · intro w₁ _ w₂ _ heq
    exact List.map_injective_iff.mpr (Fin.castSucc_injective q) heq
  · intro y hy
    simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hy
    obtain ⟨happ, hz⟩ := splitAtLast_spec y
    have hz_nil : (splitAtLast y).1 = [] := by
      rcases hz with h0 | hlast
      · exact h0
      · exfalso
        have hmem_z : Fin.last q ∈ (splitAtLast y).1 := List.mem_of_getLast? hlast
        have hmem_y : Fin.last q ∈ y := happ ▸ List.mem_append_left _ hmem_z
        exact hy.2.1 (Fin.last q) hmem_y rfl
    rw [hz_nil, List.nil_append] at happ
    refine ⟨(splitAtLast y).2, ?_, happ⟩
    simp only [Finset.mem_filter, mem_wordsOfLength_iff]
    exact ⟨by have hlen := congrArg List.length happ; simpa [hy.1] using hlen, hy.2.2⟩
  · intro w _; simp [List.map_map]

private lemma series_single_ne_last {q : ℕ} (p : Fin (q + 1) → ℝ) :
    (PowerSeries.mk fun n ↦
      ∑ y ∈ (wordsOfLength (q + 1) n).filter
          (fun y ↦ y.length = 1 ∧ y.getLast? ≠ some (Fin.last q)),
        (y.map p).prod) =
      PowerSeries.C (∑ a : Fin q, p (Fin.castSucc a)) * PowerSeries.X := by
  ext n
  have h1 : (PowerSeries.X : PowerSeries ℝ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  nth_rw 1 [h1]
  rw [PowerSeries.coeff_X_pow]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte, mul_one]
    symm
    refine Finset.sum_bij (fun a _ ↦ [Fin.castSucc a]) ?_ ?_ ?_ ?_
    · intro a _; simp [Fin.castSucc_ne_last]
    · intro a₁ _ a₂ _ h
      exact Fin.castSucc_injective q (List.singleton_injective h)
    · intro y hy
      simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hy
      rcases List.length_eq_one_iff.mp hy.1 with ⟨c, rfl⟩
      have hc : c ≠ Fin.last q := by simpa using hy.2.2
      have hlt : c.1 < q := by have := c.isLt; have : c.1 ≠ q := fun h ↦ hc (Fin.ext h); omega
      exact ⟨⟨c.1, hlt⟩, Finset.mem_univ _, by simp⟩
    · intro a _; simp
  · simp only [hn1, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [Finset.mem_filter, mem_wordsOfLength_iff] at hy
    exact absurd (hy.1.symm.trans hy.2.1) hn1

private lemma wordGF_step_identities {q : ℕ} (hq : 1 ≤ q) (p : Fin (q + 1) → ℝ)
    {ℓ k : Fin (q + 1) → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) (w : ℝ) :
    let kOpt : Fin (q + 1) → Option ℕ := fun i ↦ some (k i)
    let sq : ℝ := ∑ a : Fin q, p (Fin.castSucc a)
    let pm : ℝ := p (Fin.last q)
    let Yq : PowerSeries ℝ :=
      wordRightEndGFSeries q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc)
    let B3 : PowerSeries ℝ := blockGF3 pm (ℓ (Fin.last q)) (k (Fin.last q))
    let Φ : PowerSeries ℝ := wordDoubleGFSeries (q + 1) p ℓ kOpt w
    (w = 1 → wordRightEndGFSeries (q + 1) p ℓ kOpt =
      Φ * (1 - PowerSeries.C sq * PowerSeries.X) * Yq * B3) ∧
      Φ = (1 + Φ * (PowerSeries.C sq * PowerSeries.X)) * (1 - PowerSeries.C pm * PowerSeries.X)⁻¹ +
        PowerSeries.C (w - 1) * (Φ * (1 - PowerSeries.C sq * PowerSeries.X) * Yq * B3) := by
  intro kOpt sq pm Yq B3 Φ
  let cnt : List (Fin (q + 1)) → ℕ := generalRunWordCount (q + 1) ℓ kOpt
  set Zs : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ z ∈ (wordsOfLength (q + 1) n).filter (fun z ↦ z = [] ∨ z.getLast? = some (Fin.last q)),
      (z.map p).prod * w ^ cnt z
  set Vs : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ v ∈ (wordsOfLength (q + 1) n).filter (fun v ↦ v.getLast? ≠ some (Fin.last q)),
      (v.map p).prod * w ^ cnt v
  set Cs : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ v ∈ (wordsOfLength (q + 1) n).filter (fun v ↦ v ≠ [] ∧ v.getLast? ≠ some (Fin.last q)),
      (v.map p).prod * w ^ cnt v
  have hΦ_mk : Φ = PowerSeries.mk fun n ↦
      ∑ u ∈ (wordsOfLength (q + 1) n).filter (fun _ ↦ True), (u.map p).prod * w ^ cnt u := by
    ext n; simp [Φ, wordPGF_def, cnt]
  have hCs : Cs = Φ * (PowerSeries.C sq * PowerSeries.X) := by
    rw [hΦ_mk, ← series_single_ne_last p]
    refine mk_sum_words_eq_mul (fun _ ↦ True)
      (fun y ↦ y.length = 1 ∧ y.getLast? ≠ some (Fin.last q))
      (fun v ↦ v ≠ [] ∧ v.getLast? ≠ some (Fin.last q))
      (fun u₁ ↦ (u₁.map p).prod * w ^ cnt u₁) (fun y ↦ (y.map p).prod)
      (fun v ↦ (v.map p).prod * w ^ cnt v)
      (fun v ↦ if hv : v = [] then ([], []) else (v.dropLast, [v.getLast hv])) ?_ ?_
    · intro v ⟨hv_ne, hv_last⟩
      simp only [hv_ne, ↓reduceDIte]
      rw [List.getLast?_eq_some_getLast hv_ne] at hv_last
      exact ⟨trivial, ⟨rfl, by simpa using hv_last⟩, List.dropLast_append_getLast hv_ne⟩
    · intro u₁ y _ ⟨hy1, hy_last⟩
      rcases List.length_eq_one_iff.mp hy1 with ⟨c, rfl⟩
      have hc : c ≠ Fin.last q := by simpa using hy_last
      have hne_uc : u₁ ++ [c] ≠ [] := List.append_ne_nil_of_right_ne_nil u₁ (List.cons_ne_nil c [])
      refine ⟨⟨hne_uc, by simpa using hc⟩, ?_, ?_⟩
      · simp [hne_uc]
      · simp only [cnt, generalRunWordCount_append_ne_last ℓ kOpt u₁ hc, List.map_append,
          List.prod_append, List.map_singleton, List.prod_singleton]
        ring
  have hVs : Vs = 1 + Cs := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn0
    · have h0 : wordsOfLength (q + 1) 0 = {[]} := by ext u; simp
      rw [h0, Finset.filter_singleton, Finset.filter_singleton]
      simp [cnt]
    · have h1 : PowerSeries.coeff n (1 : PowerSeries ℝ) = 0 := by
        rw [PowerSeries.coeff_one, ite_eq_right hn0]
      rw [h1, zero_add]
      congr 1; ext v
      simp only [Finset.mem_filter, mem_wordsOfLength_iff]
      refine ⟨fun ⟨hv, hl⟩ ↦ ⟨hv, ?_, hl⟩, fun ⟨hv, _, hl⟩ ↦ ⟨hv, hl⟩⟩
      rintro rfl; exact hn0 hv.symm
  have hZs : Zs = Φ * (1 - PowerSeries.C sq * PowerSeries.X) := by
    suffices hsum : Zs + Cs = Φ by
      rw [hCs] at hsum; linear_combination hsum
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_wordDoubleGFSeries, wordPGF_def]
    have hnot : (wordsOfLength (q + 1) n).filter
        (fun v ↦ v ≠ [] ∧ v.getLast? ≠ some (Fin.last q)) =
        (wordsOfLength (q + 1) n).filter
          (fun z ↦ ¬ (z = [] ∨ z.getLast? = some (Fin.last q))) := by
      congr 1; ext v; simp [not_or]
    rw [hnot]
    exact Finset.sum_filter_add_sum_filter_not (wordsOfLength (q + 1) n)
      (fun z ↦ z = [] ∨ z.getLast? = some (Fin.last q)) (fun u ↦ (u.map p).prod * w ^ cnt u)
  set Ws : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ v ∈ (wordsOfLength (q + 1) n).filter (fun v ↦
        v.getLast? ≠ some (Fin.last q) ∧
          rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast v).2 = true),
      (v.map p).prod * w ^ cnt v
  have hWs : Ws = Zs * Yq := by
    rw [show Yq = _ from (series_castSucc_rightEnd p ℓ kOpt).symm]
    refine mk_sum_words_eq_mul
      (fun z ↦ z = [] ∨ z.getLast? = some (Fin.last q))
      (fun y ↦ (∀ x ∈ y, x ≠ Fin.last q) ∧
        rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast y).2 = true)
      (fun v ↦ v.getLast? ≠ some (Fin.last q) ∧
        rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast v).2 = true)
      (fun z ↦ (z.map p).prod * w ^ cnt z) (fun y ↦ (y.map p).prod)
      (fun v ↦ (v.map p).prod * w ^ cnt v)
      (fun v ↦ ((splitAtLast v).1, (splitAtLast v).2.map Fin.castSucc)) ?_ ?_
    · intro v ⟨_, hv_end⟩
      obtain ⟨happ, hz⟩ := splitAtLast_spec v
      refine ⟨hz, ⟨?_, by rw [splitAtLast_map_castSucc]; exact hv_end⟩, happ⟩
      intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact Fin.castSucc_ne_last a
    · intro z y hz ⟨hy_ne, hy_end⟩
      obtain ⟨happ_y, hz_y⟩ := splitAtLast_spec y
      have hzy_nil : (splitAtLast y).1 = [] := by
        rcases hz_y with h0 | hlast
        · exact h0
        · exfalso
          exact hy_ne (Fin.last q)
            (happ_y ▸ List.mem_append_left _ (List.mem_of_getLast? hlast)) rfl
      rw [hzy_nil, List.nil_append] at happ_y
      have hy_nonempty : y ≠ [] := by
        intro hnil
        rw [hnil] at hy_end
        simp [splitAtLast, rightEndGeneralRun_nil hq] at hy_end
      have hlast_zy : (z ++ y).getLast? ≠ some (Fin.last q) := by
        rw [List.getLast?_append_of_ne_nil z hy_nonempty]
        intro hyl
        exact hy_ne (Fin.last q) (List.mem_of_getLast? hyl) rfl
      have hsp_zy : splitAtLast (z ++ y) = (z, (splitAtLast y).2) := by
        nth_rw 1 [← happ_y]
        exact splitAtLast_append_map_castSucc hz (splitAtLast y).2
      refine ⟨⟨hlast_zy, by rw [hsp_zy]; exact hy_end⟩, ?_, ?_⟩
      · rw [hsp_zy, happ_y]
      · rw [← happ_y]
        simp only [cnt, generalRunWordCount_append_map_castSucc ℓ kOpt z,
          List.map_append, List.prod_append]
        ring
  set Es : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ u ∈ (wordsOfLength (q + 1) n).filter (fun u ↦ rightEndGeneralRun (q + 1) ℓ kOpt u = true),
      (u.map p).prod * w ^ cnt (trailLast u).1
  have hEs : Es = Ws * B3 := by
    rw [show B3 = _ from (series_bounded_last p (hℓk (Fin.last q))).symm]
    refine mk_sum_words_eq_mul
      (fun v ↦ v.getLast? ≠ some (Fin.last q) ∧
        rightEndGeneralRun q (ℓ ∘ Fin.castSucc) (kOpt ∘ Fin.castSucc) (splitAtLast v).2 = true)
      (fun y ↦ (∀ x ∈ y, x = Fin.last q) ∧
        ℓ (Fin.last q) ≤ y.length ∧ y.length ≤ k (Fin.last q))
      (fun u ↦ rightEndGeneralRun (q + 1) ℓ kOpt u = true)
      (fun v ↦ (v.map p).prod * w ^ cnt v) (fun y ↦ (y.map p).prod)
      (fun u ↦ (u.map p).prod * w ^ cnt (trailLast u).1)
      (fun u ↦ ((trailLast u).1, List.replicate (trailLast u).2 (Fin.last q))) ?_ ?_
    · intro u hu_end
      obtain ⟨happ, hv_last⟩ := trailLast_spec u
      have hu_eq := rightEndGeneralRun_append_replicate_last hq hℓ kOpt hv_last (trailLast u).2
      rw [happ] at hu_eq
      rw [hu_eq, Bool.and_eq_true, inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq] at hu_end
      refine ⟨⟨hv_last, hu_end.1⟩, ⟨?_, ?_⟩, happ⟩
      · intro x hx; exact (List.eq_of_mem_replicate hx)
      · simpa using hu_end.2
    · intro v y ⟨hv_last, hv_end⟩ ⟨hy_all, hy_lo, hy_hi⟩
      have hy_rep : y = List.replicate y.length (Fin.last q) :=
        List.eq_replicate_iff.mpr ⟨rfl, hy_all⟩
      have htl : trailLast (v ++ y) = (v, y.length) := by
        nth_rw 1 [hy_rep]; exact trailLast_append_replicate hv_last y.length
      have hu_end : rightEndGeneralRun (q + 1) ℓ kOpt (v ++ y) = true := by
        rw [hy_rep, rightEndGeneralRun_append_replicate_last hq hℓ kOpt hv_last y.length,
          hv_end, Bool.true_and, inRunBounds_some, Bool.and_eq_true, decide_eq_true_eq,
          decide_eq_true_eq]
        exact ⟨hy_lo, hy_hi⟩
      refine ⟨hu_end, ?_, ?_⟩
      · rw [htl, ← hy_rep]
      · rw [htl, List.map_append, List.prod_append]; ring
  set Bs : PowerSeries ℝ := PowerSeries.mk fun n ↦
    ∑ u ∈ (wordsOfLength (q + 1) n).filter (fun _ ↦ True),
      (u.map p).prod * w ^ cnt (trailLast u).1
  have hBs : Bs = Vs * (1 - PowerSeries.C pm * PowerSeries.X)⁻¹ := by
    rw [← series_all_last p]
    refine mk_sum_words_eq_mul
      (fun v ↦ v.getLast? ≠ some (Fin.last q))
      (fun y ↦ ∀ x ∈ y, x = Fin.last q)
      (fun _ ↦ True)
      (fun v ↦ (v.map p).prod * w ^ cnt v) (fun y ↦ (y.map p).prod)
      (fun u ↦ (u.map p).prod * w ^ cnt (trailLast u).1)
      (fun u ↦ ((trailLast u).1, List.replicate (trailLast u).2 (Fin.last q))) ?_ ?_
    · intro u _
      obtain ⟨happ, hv_last⟩ := trailLast_spec u
      exact ⟨hv_last, fun x hx ↦ List.eq_of_mem_replicate hx, happ⟩
    · intro v y hv_last hy_all
      have hy_rep : y = List.replicate y.length (Fin.last q) :=
        List.eq_replicate_iff.mpr ⟨rfl, hy_all⟩
      have htl : trailLast (v ++ y) = (v, y.length) := by
        nth_rw 1 [hy_rep]; exact trailLast_append_replicate hv_last y.length
      refine ⟨trivial, ?_, ?_⟩
      · rw [htl, ← hy_rep]
      · rw [htl, List.map_append, List.prod_append]; ring
  refine ⟨fun hw1 ↦ ?_, ?_⟩
  · have hEs1 : wordRightEndGFSeries (q + 1) p ℓ kOpt = Es := by
      ext n; simp [Es, hw1]
    rw [hEs1, hEs, hWs, hZs, mul_assoc]
  · have hΦ_split : Φ = Bs + PowerSeries.C (w - 1) * Es := by
      ext n
      rw [coeff_wordDoubleGFSeries, wordPGF_def, map_add, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Finset.mul_sum]
      have hterm : ∀ u : List (Fin (q + 1)),
          (u.map p).prod * w ^ cnt u =
            (u.map p).prod * w ^ cnt (trailLast u).1 +
              if rightEndGeneralRun (q + 1) ℓ kOpt u = true then
                (w - 1) * ((u.map p).prod * w ^ cnt (trailLast u).1)
              else 0 := fun u ↦ by
        obtain ⟨happ, hv_last⟩ := trailLast_spec u
        have hcnt := generalRunWordCount_append_replicate_last hq ℓ kOpt hv_last (trailLast u).2
        rw [happ] at hcnt
        change (u.map p).prod * w ^ generalRunWordCount (q + 1) ℓ kOpt u = _
        rw [hcnt]
        cases hre : rightEndGeneralRun (q + 1) ℓ kOpt u
        · simp [cnt]
        · simp only [↓reduceIte, pow_add, pow_one, cnt]; ring
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_add_distrib,
        Finset.filter_true_of_mem (fun _ _ ↦ trivial), Finset.sum_filter]
    nth_rw 1 [hΦ_split]
    rw [hBs, hVs, hCs, hEs, hWs, hZs]

/-- Formal power-series identity for `wordRightEndGFSeries` of unified `(ℓ, k)`-runs for all
`1 ≤ m`. -/
theorem wordRightEndGFSeries_unified_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) :
    wordRightEndGFSeries m p ℓ (fun i ↦ some (k i)) =
      (runProdPoly m p ℓ k).toPowerSeries * (rightEndDenPoly m p).toPowerSeries⁻¹ := by
  induction m with
  | zero => omega
  | succ q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · exact wordRightEndGFSeries_unified_one p hℓ hℓk
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
      have hstep := (wordGF_step_identities hq1 p hℓ hℓk 1).1 rfl
      have hΦ1 : wordDoubleGFSeries (q + 1) p ℓ (fun i ↦ some (k i)) 1 =
          (1 - PowerSeries.C (∑ i : Fin (q + 1), p i) * PowerSeries.X)⁻¹ :=
        wordDoubleGFSeries_one _ _ _ _
      have hYq : wordRightEndGFSeries q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
            ((fun i ↦ some (k i)) ∘ Fin.castSucc) =
          (runProdPoly q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc) (k ∘ Fin.castSucc)).toPowerSeries *
            (rightEndDenPoly q (p ∘ Fin.castSucc)).toPowerSeries⁻¹ :=
        ih hq1 (p ∘ Fin.castSucc) (fun i ↦ hℓ (Fin.castSucc i)) (fun i ↦ hℓk (Fin.castSucc i))
      rw [hstep, hΦ1, hYq]
      set s' : ℝ := ∑ a : Fin q, p (Fin.castSucc a)
      set s : ℝ := ∑ i : Fin (q + 1), p i
      set pm : ℝ := p (Fin.last q)
      set Us' : PowerSeries ℝ := 1 - PowerSeries.C s' * PowerSeries.X
      set Us : PowerSeries ℝ := 1 - PowerSeries.C s * PowerSeries.X
      set Um : PowerSeries ℝ := 1 - PowerSeries.C pm * PowerSeries.X
      set I : PowerSeries ℝ := (internalFactorPoly (q + 1) p).toPowerSeries
      have hUs' : PowerSeries.constantCoeff Us' ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero' s'
      have hUs : PowerSeries.constantCoeff Us ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero' s
      have hUm : PowerSeries.constantCoeff Um ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero' pm
      have hI : PowerSeries.constantCoeff I ≠ 0 := by
        rw [Polynomial.constantCoeff_coe, coeff_zero_internalFactorPoly]; exact one_ne_zero
      have hDen_succ : PowerSeries.constantCoeff (rightEndDenPoly (q + 1) p).toPowerSeries ≠ 0 :=
        constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero (q + 1) p
      rw [PowerSeries.eq_mul_inv_iff_mul_eq hDen_succ]
      have hDen_q : (rightEndDenPoly q (p ∘ Fin.castSucc)).toPowerSeries = Us' * I := by
        rw [rightEndDenPoly_castSucc_eq]; push_cast; rfl
      have hDen_q_inv : (rightEndDenPoly q (p ∘ Fin.castSucc)).toPowerSeries⁻¹ = Us'⁻¹ * I⁻¹ := by
        rw [hDen_q, inv_mul_inv_eq' hUs' hI]
      have hDen_s : (rightEndDenPoly (q + 1) p).toPowerSeries = Us * I * Um := by
        rw [rightEndDenPoly_succ p hq1]; push_cast; rfl
      calc
        Us⁻¹ * Us' *
            ((runProdPoly q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
                (k ∘ Fin.castSucc)).toPowerSeries *
              (rightEndDenPoly q (p ∘ Fin.castSucc)).toPowerSeries⁻¹) *
            blockGF3 pm (ℓ (Fin.last q)) (k (Fin.last q)) *
            (rightEndDenPoly (q + 1) p).toPowerSeries
            = (runProdPoly q (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
                (k ∘ Fin.castSucc)).toPowerSeries *
              (blockDiffPoly pm (ℓ (Fin.last q)) (k (Fin.last q))).toPowerSeries *
              (Us⁻¹ * Us) * (Us' * Us'⁻¹) * (I⁻¹ * I) * (Um⁻¹ * Um) := by
            rw [hDen_q_inv, hDen_s, blockGF3_def]; ring
        _ = (runProdPoly (q + 1) p ℓ k).toPowerSeries := by
            rw [PowerSeries.inv_mul_cancel Us hUs, PowerSeries.mul_inv_cancel Us' hUs',
              PowerSeries.inv_mul_cancel I hI, PowerSeries.inv_mul_cancel Um hUm,
              runProdPoly_succ, Polynomial.coe_mul]
            ring

/-- Polynomial-product form of `wordDoubleGFSeries` for unified `(ℓ, k)`-runs when `2 ≤ m` and
`∑ i, p i = 1`. -/
theorem wordDoubleGFSeries_unified_mul_den_eq {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp_sum : ∑ i : Fin m, p i = 1) {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) (w : ℝ) :
    wordDoubleGFSeries m p ℓ (fun i ↦ some (k i)) w *
        (doubleGFDenPoly m p ℓ k w).toPowerSeries =
      (internalFactorPoly m p).toPowerSeries := by
  induction m with
  | zero => omega
  | succ m' _ =>
    have hm' : 1 ≤ m' := by omega
    have hstep := (wordGF_step_identities hm' p hℓ hℓk w).2
    have hYq : wordRightEndGFSeries m' (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
          ((fun i ↦ some (k i)) ∘ Fin.castSucc) =
        (runProdPoly m' (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc) (k ∘ Fin.castSucc)).toPowerSeries *
          (rightEndDenPoly m' (p ∘ Fin.castSucc)).toPowerSeries⁻¹ :=
      wordRightEndGFSeries_unified_eq hm' (p ∘ Fin.castSucc)
        (fun i ↦ hℓ (Fin.castSucc i)) (fun i ↦ hℓk (Fin.castSucc i))
    set Φ := wordDoubleGFSeries (m' + 1) p ℓ (fun i ↦ some (k i)) w
    set sq : ℝ := ∑ a : Fin m', p (Fin.castSucc a)
    set pm : ℝ := p (Fin.last m')
    set Us' : PowerSeries ℝ := 1 - PowerSeries.C sq * PowerSeries.X
    set Um : PowerSeries ℝ := 1 - PowerSeries.C pm * PowerSeries.X
    set I : PowerSeries ℝ := (internalFactorPoly (m' + 1) p).toPowerSeries
    have hUs' : PowerSeries.constantCoeff Us' ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero' sq
    have hUm : PowerSeries.constantCoeff Um ≠ 0 := constantCoeff_one_sub_C_mul_X_ne_zero' pm
    have hI : PowerSeries.constantCoeff I ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, coeff_zero_internalFactorPoly]; exact one_ne_zero
    have hDen_q : (rightEndDenPoly m' (p ∘ Fin.castSucc)).toPowerSeries = Us' * I := by
      rw [rightEndDenPoly_castSucc_eq]; push_cast; rfl
    have hDen_q_inv : (rightEndDenPoly m' (p ∘ Fin.castSucc)).toPowerSeries⁻¹ =
        Us'⁻¹ * I⁻¹ := by rw [hDen_q, inv_mul_inv_eq' hUs' hI]
    have hs_pm : sq + pm = 1 := by
      have h := hp_sum; rw [Fin.sum_univ_castSucc] at h; exact h
    have h1sub : Um - PowerSeries.C sq * PowerSeries.X = 1 - PowerSeries.X := by
      have hsumX : (PowerSeries.C pm + PowerSeries.C sq) * PowerSeries.X = PowerSeries.X := by
        rw [← map_add, add_comm, hs_pm, map_one, one_mul]
      simp only [Um]; linear_combination -hsumX
    have hstep_mul : Φ * Um * I =
        I + Φ * (PowerSeries.C sq * PowerSeries.X) * I +
          PowerSeries.C (w - 1) * Φ *
            (runProdPoly m' (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
              (k ∘ Fin.castSucc)).toPowerSeries *
            (blockDiffPoly pm (ℓ (Fin.last m')) (k (Fin.last m'))).toPowerSeries := by
      have hmul := congrArg (fun S ↦ S * Um * I) hstep
      rw [hYq, hDen_q_inv, blockGF3_def] at hmul
      calc
        Φ * Um * I
            = (1 + Φ * (PowerSeries.C sq * PowerSeries.X)) * (Um⁻¹ * Um) * I +
                PowerSeries.C (w - 1) * Φ * (Us' * Us'⁻¹) *
                  (runProdPoly m' (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
                    (k ∘ Fin.castSucc)).toPowerSeries *
                  (I⁻¹ * I) *
                  (blockDiffPoly pm (ℓ (Fin.last m')) (k (Fin.last m'))).toPowerSeries *
                  (Um⁻¹ * Um) := by rw [hmul]; ring
        _ = _ := by
            rw [PowerSeries.inv_mul_cancel Um hUm, PowerSeries.mul_inv_cancel Us' hUs',
              PowerSeries.inv_mul_cancel I hI]
            ring
    have hDen_eq : (doubleGFDenPoly (m' + 1) p ℓ k w).toPowerSeries =
        (Um - PowerSeries.C sq * PowerSeries.X) * I -
          PowerSeries.C (w - 1) *
            (runProdPoly m' (p ∘ Fin.castSucc) (ℓ ∘ Fin.castSucc)
              (k ∘ Fin.castSucc)).toPowerSeries *
            (blockDiffPoly pm (ℓ (Fin.last m')) (k (Fin.last m'))).toPowerSeries := by
      rw [h1sub, doubleGFDenPoly_def, runProdPoly_succ]
      push_cast; ring
    rw [hDen_eq]
    linear_combination hstep_mul

/-- Formal power-series identity for `wordDoubleGFSeries` of unified `(ℓ, k)`-runs when `2 ≤ m`
and `∑ i, p i = 1`. -/
theorem wordDoubleGFSeries_unified_eq {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp_sum : ∑ i : Fin m, p i = 1) {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i)
    (hℓk : ∀ i, ℓ i ≤ k i) (w : ℝ) :
    wordDoubleGFSeries m p ℓ (fun i ↦ some (k i)) w =
      (internalFactorPoly m p).toPowerSeries * (doubleGFDenPoly m p ℓ k w).toPowerSeries⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_toPowerSeries_doubleGFDenPoly_ne_zero p w (by omega) hℓ)]
  exact wordDoubleGFSeries_unified_mul_den_eq hm hp_sum hℓ hℓk w

private lemma coeff_mul_eq_of_coeff_eq_le {A₁ A₂ B₁ B₂ : PowerSeries ℝ} {n : ℕ}
    (hA : ∀ j ≤ n, PowerSeries.coeff j A₁ = PowerSeries.coeff j A₂)
    (hB : ∀ j ≤ n, PowerSeries.coeff j B₁ = PowerSeries.coeff j B₂) :
    PowerSeries.coeff n (A₁ * B₁) = PowerSeries.coeff n (A₂ * B₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  rw [hA ab.1 (by omega), hB ab.2 (by omega)]

private lemma toPowerSeries_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    (∏ i ∈ s, f i).toPowerSeries = ∏ i ∈ s, (f i).toPowerSeries := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.coe_mul, ih]

private lemma coeff_generalRunProdPoly_eq_of_le {m : ℕ} (p : Fin m → ℝ) (ℓ : Fin m → ℕ)
    (kOpt : Fin m → Option ℕ) {K : Fin m → ℕ} {n : ℕ}
    (hnone : ∀ i, kOpt i = none → n ≤ K i) (hsome : ∀ i k, kOpt i = some k → K i = k) :
    ∀ d ≤ n,
      (generalRunProdPoly m p ℓ kOpt).coeff d = (runProdPoly m p ℓ K).coeff d := by
  have hfac : ∀ (i : Fin m) (d : ℕ), d ≤ n →
      PowerSeries.coeff d (generalBlockPoly (p i) (ℓ i) (kOpt i)).toPowerSeries =
        PowerSeries.coeff d (blockDiffPoly (p i) (ℓ i) (K i)).toPowerSeries := fun i d hd ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
    cases hk : kOpt i with
    | none =>
      have hnK : n ≤ K i := hnone i hk
      simp [blockDiffPoly_def, Polynomial.coeff_monomial, show K i + 1 ≠ d by omega]
    | some k =>
      simp [hsome i k hk]
  suffices hprod : ∀ (s : Finset (Fin m)) (d : ℕ), d ≤ n →
      PowerSeries.coeff d (∏ i ∈ s, (generalBlockPoly (p i) (ℓ i) (kOpt i)).toPowerSeries) =
        PowerSeries.coeff d (∏ i ∈ s, (blockDiffPoly (p i) (ℓ i) (K i)).toPowerSeries) by
    intro d hd
    have h := hprod Finset.univ d hd
    rw [generalRunProdPoly_def, runProdPoly_def, ← Polynomial.coeff_coe, ← Polynomial.coeff_coe,
      toPowerSeries_prod, toPowerSeries_prod]
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty => intro d _; simp
  | insert i s hi ih =>
    intro d hd
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact coeff_mul_eq_of_coeff_eq_le (fun j hj ↦ hfac i j (hj.trans hd))
      (fun j hj ↦ ih j (hj.trans hd))

/-- Formal power-series identity for `wordRightEndGFSeries` for arbitrary upper-bound profiles
`kOpt : Fin m → Option ℕ` (`1 ≤ m`). -/
theorem wordRightEndGFSeries_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) :
    wordRightEndGFSeries m p ℓ kOpt =
      (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (rightEndDenPoly m p).toPowerSeries⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero m p)]
  ext n
  let K : Fin m → ℕ := fun i ↦ match kOpt i with | some k => k | none => max (ℓ i) n
  have hℓK : ∀ i, ℓ i ≤ K i := fun i ↦ by
    cases hk : kOpt i with
    | none => simp [K, hk]
    | some k => simpa [K, hk] using hℓk i k hk
  have hnone : ∀ i, kOpt i = none → n ≤ K i := fun i hk ↦ by simp [K, hk]
  have hsome : ∀ i k, kOpt i = some k → K i = k := fun i k hk ↦ by simp [K, hk]
  have hY_le : ∀ j ≤ n, PowerSeries.coeff j (wordRightEndGFSeries m p ℓ kOpt) =
      PowerSeries.coeff j (wordRightEndGFSeries m p ℓ (fun i ↦ some (K i))) := fun j hj ↦ by
    rw [coeff_wordRightEndGFSeries, coeff_wordRightEndGFSeries]
    congr 1; ext u
    simp only [Finset.mem_filter, mem_wordsOfLength_iff]
    refine and_congr_right fun hu ↦ ?_
    rw [rightEndGeneralRun_eq_unified_of_length_le
      (fun i hi ↦ by rw [hu]; exact hj.trans (hnone i hi)) hsome, rightEndUnifiedRun_def]
  rw [coeff_mul_eq_of_coeff_eq_le hY_le (fun _ _ ↦ rfl)]
  have hunif : wordRightEndGFSeries m p ℓ (fun i ↦ some (K i)) *
      (rightEndDenPoly m p).toPowerSeries = (runProdPoly m p ℓ K).toPowerSeries := by
    rw [wordRightEndGFSeries_unified_eq hm p hℓ hℓK, mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero m p),
      mul_one]
  rw [hunif, Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact (coeff_generalRunProdPoly_eq_of_le p ℓ kOpt hnone hsome n le_rfl).symm

/-- Formal power-series identity for `wordRightEndCompGFSeries` for arbitrary upper-bound profiles
`kOpt : Fin m → Option ℕ` (`1 ≤ m`). -/
theorem wordRightEndCompGFSeries_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) {ℓ : Fin m → ℕ}
    {kOpt : Fin m → Option ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) :
    wordRightEndCompGFSeries m p ℓ kOpt =
      (Polynomial.C (∑ i : Fin m, p i) * Polynomial.X *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
            (1 - Polynomial.C (p i) * Polynomial.X)) -
        generalRunProdPoly m p ℓ kOpt).toPowerSeries *
        (rightEndDenPoly m p).toPowerSeries⁻¹ := by
  have hsum := wordRightEndGFSeries_add_comp_eq hm p ℓ kOpt
  have hY := wordRightEndGFSeries_eq hm p hℓ hℓk
  have hN : wordRightEndCompGFSeries m p ℓ kOpt =
      (PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X) *
        (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X)⁻¹ -
        (generalRunProdPoly m p ℓ kOpt).toPowerSeries *
          (rightEndDenPoly m p).toPowerSeries⁻¹ := by
    linear_combination hsum - hY
  rw [hN]
  have hDen0 : PowerSeries.constantCoeff (rightEndDenPoly m p).toPowerSeries ≠ 0 :=
    constantCoeff_toPowerSeries_rightEndDenPoly_ne_zero m p
  have hUs0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X) ≠ 0 :=
    constantCoeff_one_sub_C_mul_X_ne_zero' _
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hDen0, sub_mul,
    mul_assoc (generalRunProdPoly m p ℓ kOpt).toPowerSeries,
    PowerSeries.inv_mul_cancel _ hDen0, mul_one]
  set F : Polynomial ℝ :=
    ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
      (1 - Polynomial.C (p i) * Polynomial.X)
  have hDen_eq : (rightEndDenPoly m p).toPowerSeries =
      (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X) * F.toPowerSeries := by
    rw [rightEndDenPoly_def]; push_cast; rfl
  rw [hDen_eq, mul_assoc (PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X),
    ← mul_assoc (1 - PowerSeries.C (∑ i : Fin m, p i) * PowerSeries.X)⁻¹,
    PowerSeries.inv_mul_cancel _ hUs0, one_mul]
  push_cast; rfl

/-- Formal power-series identity for `wordRightEndCompGFSeries` of unified `(ℓ, k)`-runs for all
`1 ≤ m`. -/
theorem wordRightEndCompGFSeries_unified_eq {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ)
    {ℓ k : Fin m → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i, ℓ i ≤ k i) :
    wordRightEndCompGFSeries m p ℓ (fun i ↦ some (k i)) =
      (Polynomial.C (∑ i : Fin m, p i) * Polynomial.X *
          (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ 1 ≤ i.1),
            (1 - Polynomial.C (p i) * Polynomial.X)) -
        runProdPoly m p ℓ k).toPowerSeries *
        (rightEndDenPoly m p).toPowerSeries⁻¹ := by
  simpa using wordRightEndCompGFSeries_eq hm p hℓ
    (kOpt := fun i ↦ some (k i)) (by intro i k' hk'; cases hk'; exact hℓk i)

/-- Polynomial-product form of `wordDoubleGFSeries` for arbitrary upper-bound profiles
`kOpt : Fin m → Option ℕ` when `2 ≤ m` and `∑ i, p i = 1`. -/
theorem wordDoubleGFSeries_mul_den_eq {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp_sum : ∑ i : Fin m, p i = 1) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (w : ℝ) :
    wordDoubleGFSeries m p ℓ kOpt w * (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries =
      (internalFactorPoly m p).toPowerSeries := by
  ext n
  let K : Fin m → ℕ := fun i ↦ match kOpt i with | some k => k | none => max (ℓ i) n
  have hℓK : ∀ i, ℓ i ≤ K i := fun i ↦ by
    cases hk : kOpt i with
    | none => simp [K, hk]
    | some k => simpa [K, hk] using hℓk i k hk
  have hnone : ∀ i, kOpt i = none → n ≤ K i := fun i hk ↦ by simp [K, hk]
  have hsome : ∀ i k, kOpt i = some k → K i = k := fun i k hk ↦ by simp [K, hk]
  have hΦ_le : ∀ j ≤ n, PowerSeries.coeff j (wordDoubleGFSeries m p ℓ kOpt w) =
      PowerSeries.coeff j (wordDoubleGFSeries m p ℓ (fun i ↦ some (K i)) w) := fun j hj ↦ by
    rw [coeff_wordDoubleGFSeries, coeff_wordDoubleGFSeries, wordPGF_def, wordPGF_def]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [mem_wordsOfLength_iff] at hu
    rw [generalRunWordCount_eq_unified_of_length_le
      (fun i hi ↦ by rw [hu]; exact hj.trans (hnone i hi)) hsome, unifiedRunWordCount_def]
  have hDen_le : ∀ j ≤ n,
      PowerSeries.coeff j (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries =
        PowerSeries.coeff j (doubleGFDenPoly m p ℓ K w).toPowerSeries := fun j hj ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, generalDoubleGFDenPoly_def,
      doubleGFDenPoly_def, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      coeff_generalRunProdPoly_eq_of_le p ℓ kOpt hnone hsome j hj]
  rw [coeff_mul_eq_of_coeff_eq_le hΦ_le hDen_le,
    wordDoubleGFSeries_unified_mul_den_eq hm hp_sum hℓ hℓK w]

/-- Formal power-series identity for `wordDoubleGFSeries` for arbitrary upper-bound profiles
`kOpt : Fin m → Option ℕ` when `2 ≤ m` and `∑ i, p i = 1`. -/
theorem wordDoubleGFSeries_eq {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp_sum : ∑ i : Fin m, p i = 1) {ℓ : Fin m → ℕ} {kOpt : Fin m → Option ℕ}
    (hℓ : ∀ i, 1 ≤ ℓ i) (hℓk : ∀ i k, kOpt i = some k → ℓ i ≤ k) (w : ℝ) :
    wordDoubleGFSeries m p ℓ kOpt w =
      (internalFactorPoly m p).toPowerSeries *
        (generalDoubleGFDenPoly m p ℓ kOpt w).toPowerSeries⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_toPowerSeries_generalDoubleGFDenPoly_ne_zero p kOpt w (by omega) hℓ)]
  exact wordDoubleGFSeries_mul_den_eq hm hp_sum hℓ hℓk w

end Papers.arxiv_2410_00571
