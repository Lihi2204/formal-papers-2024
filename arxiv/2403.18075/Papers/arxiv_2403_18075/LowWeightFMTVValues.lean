module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.FESBasis
public import Papers.arxiv_2403_18075.SymmetricValues

/-!
# Low-Weight FMTV Basis Generating Sets and Weight 4--5 Computations (`thm:FMTVbasis`)

This module formalizes the weight-$w$ FMTV calculations (`main.tex` lines 800--801) and the
generating sets of Theorem 3.13 (`\label{thm:FMTVbasis}`, `main.tex` lines 805--816) for
$1 \le w \le 6$ of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric
(Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. Generating sets and $\mathbb{Q}$-dimension upper bounds for $\mathsf{FMTV}_w$ ($1 \le w \le 6$),
   repairing weight $w = 5$ to $\langle \beta_5, \zeta_{\mathcal{A}}(\bar{1}, 2, 2),
   \zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2) \rangle$.
2. Explicit formulas for $T_{\mathcal{A}}(1, 1, 2)$, $\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2)$,
   and the repaired identity for $T_{\mathcal{A}}(1, 2, 2)$.
3. Unconditional prime-$7$ counterexample
   (`finiteMultipleT_one_two_two_literal_false_at_prime_seven`) to the literal displayed formula
   for $T_{\mathcal{A}}(1, 2, 2)$ in `main.tex` line 801.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section LowWeightFMTVValues

/-- Enumerates all positive integer compositions of weight $w$ ($2^{w-1}$ compositions for
$w \ge 1$). -/
def allPosLists : ℕ → List (List ℕ+)
  | 0 => [[]]
  | w + 1 =>
      (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        (allPosLists (w - i)).map (a :: ·)

lemma allPosLists_def (w : ℕ) : allPosLists w = match w with
    | 0 => [[]]
    | w + 1 => (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        (allPosLists (w - i)).map (a :: ·) := by
  cases w with | zero => simp [allPosLists] | succ w => rw [allPosLists]

/-- Structural-recursion variant of `allPosLists` for kernel reduction in `by decide`. -/
def allPosListsFuel : ℕ → ℕ → List (List ℕ+)
  | 0, _ => [[]]
  | _ + 1, 0 => [[]]
  | fuel + 1, w + 1 =>
      (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        (allPosListsFuel fuel (w - i)).map (a :: ·)

lemma allPosListsFuel_eq :
    ∀ (n w : ℕ), w ≤ n → allPosListsFuel n w = allPosLists w
  | 0, 0, _ => by rw [allPosLists_def]; rfl
  | 0, _ + 1, h => by omega
  | _ + 1, 0, _ => by rw [allPosLists_def]; rfl
  | n + 1, w + 1, h => by
      dsimp only [allPosListsFuel]
      rw [allPosLists_def]
      dsimp only
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hiw : w - i ≤ n := by rw [List.mem_range] at hi; omega
      rw [allPosListsFuel_eq n (w - i) hiw]

private lemma mem_allPosLists_of_sum_aux :
    ∀ (n w : ℕ) {s : List ℕ+}, w ≤ n → (s.map PNat.val).sum = w → s ∈ allPosLists w
  | 0, 0, [], _, _ => by simp [allPosLists]
  | 0, 0, x :: _, _, hws => by simp at hws
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, [], _, _ => by simp [allPosLists]
  | n + 1, 0, x :: _, _, hws => by simp at hws
  | n + 1, w + 1, [], _, hws => by simp at hws
  | n + 1, w + 1, x :: xs, hwn, hws => by
      simp only [allPosLists, List.mem_flatMap, List.mem_range, List.mem_map]
      have hws' : (x : ℕ) + (xs.map PNat.val).sum = w + 1 := by
        simpa [List.map_cons, List.sum_cons] using hws
      have hx1 : 1 ≤ (x : ℕ) := x.pos
      have hx_le : (x : ℕ) ≤ w + 1 := by omega
      have hsub : w - ((x : ℕ) - 1) = w + 1 - (x : ℕ) := by omega
      refine ⟨(x : ℕ) - 1, by omega, xs, ?_, ?_⟩
      · rw [hsub]
        exact mem_allPosLists_of_sum_aux n (w + 1 - (x : ℕ)) (by omega) (by omega)
      · congr 1
        apply Subtype.ext
        change ((Nat.succPNat ((x : ℕ) - 1) : ℕ+) : ℕ) = (x : ℕ)
        rw [Nat.succPNat_coe]
        omega

private lemma sum_of_mem_allPosLists_aux :
    ∀ (n w : ℕ) {s : List ℕ+}, w ≤ n → s ∈ allPosLists w → (s.map PNat.val).sum = w
  | 0, 0, s, _, hs => by simp only [allPosLists, List.mem_singleton] at hs; subst hs; rfl
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, s, _, hs => by simp only [allPosLists, List.mem_singleton] at hs; subst hs; rfl
  | n + 1, w + 1, s, hwn, hs => by
      simp only [allPosLists, List.mem_flatMap, List.mem_range, List.mem_map] at hs
      rcases hs with ⟨i, hi, r, hr, rfl⟩
      have ihr := sum_of_mem_allPosLists_aux n (w - i) (by omega) hr
      simp only [List.map_cons, List.sum_cons, Nat.succPNat_coe]; omega

lemma mem_allPosLists_iff {w : ℕ} {s : List ℕ+} :
    s ∈ allPosLists w ↔ (s.map PNat.val).sum = w :=
  ⟨sum_of_mem_allPosLists_aux w w le_rfl, mem_allPosLists_of_sum_aux w w le_rfl⟩

/-- Generating list for $\mathsf{FMTV}_w$ ($1 \le w \le 6$) in Theorem 3.13 (repaired at $w = 5$).
-/
noncomputable def fmtvGens : ℕ → List KanekoZagierRing
  | 1 => [fermatQuotientTwo]
  | 2 => []
  | 3 => [bernoulliKanekoZagier 3]
  | 4 => [fermatQuotientTwo * bernoulliKanekoZagier 3, finiteEulerSum [.pos 1, .neg 3]]
  | 5 => [bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
      finiteEulerSum [.neg 1, .neg 2, .pos 2]]
  | 6 => [bernoulliKanekoZagier 3 ^ 2, fermatQuotientTwo * bernoulliKanekoZagier 5,
      finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2]]
  | _ => []

/-- Coordinate unit vector of length `K` supported at index `k`. -/
def unitVecZ (K k : ℕ) : List ℤ :=
  (List.range K).map fun j ↦ if j = k then 1 else 0

lemma unitVecZ_def (K k : ℕ) :
    unitVecZ K k = (List.range K).map fun j ↦ if j = k then 1 else 0 := rfl

private lemma unitVecZ_length (K k : ℕ) : (unitVecZ K k).length = K := by
  simp [unitVecZ]

/-- Checks that `tVecs` matches `evalIntExprToVec` applied to `fmtvSignIntExpr` over
`allPosListsFuel w w`. -/
def checkFmtvTVecs (sTree : BinTree (List SignedIndex)) (cTree : BinTree (ℕ × ℕ))
    (xTree : BinTree (List ℤ)) (D H N K w : ℕ) (tVecs : List (List ℤ)) : Bool :=
  (allPosListsFuel w w).length == tVecs.length &&
    ((allPosListsFuel w w).zip tVecs).all fun (s, t) ↦
      evalIntExprToVec sTree cTree xTree D H N K (fmtvSignIntExpr s) == some t

private lemma fmtvSubspace_eq_span_unitVecs_of_cert {w D H N K : ℕ} {dAll : ℤ}
    (C : FESWeightCert w D H N K dAll) (unitIdx : List ℕ) (tVecs : List (List ℤ))
    (witTG witGT : List (ℤ × List ℤ))
    (ht : checkFmtvTVecs C.sTree C.cTree C.xTree D H N K w tVecs = true)
    (htg : checkIntVecSpanSub K tVecs (unitIdx.map (unitVecZ K)) witTG = true)
    (hgt : checkIntVecSpanSub K (unitIdx.map (unitVecZ K)) tVecs witGT = true) :
    fmtvSubspace w =
      Submodule.span ℚ
        ({x | x ∈ (unitIdx.map (unitVecZ K)).map (intVecEval (fesGens w))} :
          Set KanekoZagierRing) := by
  dsimp only [checkFmtvTVecs] at ht
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
  rcases ht with ⟨hlen, hall⟩
  have hunit_len : ∀ b ∈ unitIdx.map (unitVecZ K), b.length = K := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨k, _, rfl⟩
    exact unitVecZ_length K k
  have ht_each : ∀ i (hi : i < (allPosListsFuel w w).length),
      ∃ (_ : i < tVecs.length),
        (tVecs[i]'(hlen ▸ hi)).length = K ∧
          ((dAll : ℚ) * (2 : ℚ) ^ (allPosListsFuel w w)[i].length) •
            finiteMultipleT ((allPosListsFuel w w)[i].map PNat.val) =
          intVecEval (fesGens w) (tVecs[i]'(hlen ▸ hi)) := by
    intro i hi
    have hi' : i < tVecs.length := hlen ▸ hi
    refine ⟨hi', ?_⟩
    have hmem : ((allPosListsFuel w w)[i], tVecs[i]) ∈ (allPosListsFuel w w).zip tVecs := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hi, hi'], by simp [List.getElem_zip]⟩
    have hchk := hall ((allPosListsFuel w w)[i], tVecs[i]) hmem
    dsimp only at hchk
    have hev := evalIntExprToVec_sound C (fmtvSignIntExpr (allPosListsFuel w w)[i]) hchk
    refine ⟨hev.1, ?_⟩
    rw [intExprEval_fmtvSignIntExpr, smul_smul] at hev
    exact hev.2
  have ht_len : ∀ t ∈ tVecs, t.length = K := by
    intro t htmem
    rw [List.mem_iff_getElem] at htmem
    obtain ⟨i, hi', rfl⟩ := htmem
    exact (ht_each i (hlen.symm ▸ hi')).2.1
  have hfmtv_eq : fmtvSubspace w =
      Submodule.span ℚ ({x | x ∈ tVecs.map (intVecEval (fesGens w))} : Set KanekoZagierRing) := by
    apply le_antisymm
    · rw [fmtvSubspace_def]
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      rcases hx with ⟨s, hs, rfl⟩
      have hsm : s ∈ allPosListsFuel w w := by
        rw [allPosListsFuel_eq w w le_rfl]; exact mem_allPosLists_iff.mpr hs
      rw [List.mem_iff_getElem] at hsm
      obtain ⟨i, hi, rfl⟩ := hsm
      obtain ⟨hi', _, heq⟩ := ht_each i hi
      have hc : (dAll : ℚ) * (2 : ℚ) ^ (allPosListsFuel w w)[i].length ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr C.hdAll) (pow_ne_zero _ two_ne_zero)
      have hmem_span : intVecEval (fesGens w) tVecs[i] ∈
          Submodule.span ℚ ({x | x ∈ tVecs.map (intVecEval (fesGens w))} : Set KanekoZagierRing) :=
        Submodule.subset_span (List.mem_map.mpr ⟨tVecs[i], List.getElem_mem hi', rfl⟩)
      rw [← heq] at hmem_span
      have hres := Submodule.smul_mem _ ((dAll : ℚ) * (2 : ℚ) ^ (allPosListsFuel w w)[i].length)⁻¹
        hmem_span
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hres
    · refine Submodule.span_le.mpr fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, List.mem_map] at hx
      rcases hx with ⟨t, htmem, rfl⟩
      rw [List.mem_iff_getElem] at htmem
      obtain ⟨i, hi', rfl⟩ := htmem
      have hi : i < (allPosListsFuel w w).length := hlen.symm ▸ hi'
      obtain ⟨_, _, heq⟩ := ht_each i hi
      have hsm : (allPosListsFuel w w)[i] ∈ allPosLists w := by
        rw [← allPosListsFuel_eq w w le_rfl]; exact List.getElem_mem hi
      have hmem_fmtv : finiteMultipleT ((allPosListsFuel w w)[i].map PNat.val) ∈ fmtvSubspace w :=
        Submodule.subset_span ⟨_, mem_allPosLists_iff.mp hsm, rfl⟩
      rw [← heq]
      exact Submodule.smul_mem _ _ hmem_fmtv
  rw [hfmtv_eq]
  exact le_antisymm
    (span_le_of_checkIntVecSpanSub (fesGens w) K C.hK hunit_len htg)
    (span_le_of_checkIntVecSpanSub (fesGens w) K C.hK ht_len hgt)

private lemma map_unitVecZ_intVecEval (L : List KanekoZagierRing) (K : ℕ) (hK : K = L.length)
    {k : ℕ} (hk : k < L.length) :
    intVecEval L (unitVecZ K k) = L[k] := by
  subst hK; simpa [unitVecZ_def] using intVecEval_unit L hk 1

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 1$):
$\mathsf{FMTV}_1 = \langle \mathtt{q}_2 \rangle$. -/
theorem fmtvSubspace_one_eq_span :
    fmtvSubspace 1 = Submodule.span ℚ ({fermatQuotientTwo} : Set KanekoZagierRing) := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertOne [0] fmtvTVecs1 fmtvWitTG1 fmtvWitGT1
    (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil]
  rw [map_unitVecZ_intVecEval (fesGens 1) 1 (by simp [fesGens_def]) (k := 0)
    (by simp [fesGens_def])]
  simp only [fesGens_def, List.getElem_cons_zero]; congr 1; ext x; simp

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 2$): $\mathsf{FMTV}_2 = \langle 0 \rangle = \bot$. -/
theorem fmtvSubspace_two_eq_bot : fmtvSubspace 2 = ⊥ := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertTwo [] fmtvTVecs2 fmtvWitTG2 fmtvWitGT2
    (by decide) (by decide) (by decide)]
  simp

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 3$): $\mathsf{FMTV}_3 = \langle \beta_3 \rangle$. -/
theorem fmtvSubspace_three_eq_span :
    fmtvSubspace 3 = Submodule.span ℚ ({bernoulliKanekoZagier 3} : Set KanekoZagierRing) := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertThree [1] fmtvTVecs3 fmtvWitTG3 fmtvWitGT3
    (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil]
  rw [map_unitVecZ_intVecEval (fesGens 3) 2 (by simp [fesGens_def]) (k := 1)
    (by simp [fesGens_def])]
  simp only [fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; ext x; simp

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 4$):
$\mathsf{FMTV}_4 = \langle \mathtt{q}_2\beta_3, \zeta_{\mathcal{A}}(1, \bar{3}) \rangle$. -/
theorem fmtvSubspace_four_eq_span :
    fmtvSubspace 4 =
      Submodule.span ℚ ({fermatQuotientTwo * bernoulliKanekoZagier 3,
        finiteEulerSum [.pos 1, .neg 3]} : Set KanekoZagierRing) := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertFour [1, 2] fmtvTVecs4 fmtvWitTG4 fmtvWitGT4
    (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil]
  rw [map_unitVecZ_intVecEval (fesGens 4) 3 (by simp [fesGens_def]) (k := 1)
      (by simp [fesGens_def]),
    map_unitVecZ_intVecEval (fesGens 4) 3 (by simp [fesGens_def]) (k := 2)
      (by simp [fesGens_def])]
  simp only [fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; ext x; simp

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 5$, repaired):
$\mathsf{FMTV}_5 = \langle \beta_5, \zeta_{\mathcal{A}}(\bar{1}, 2, 2),
  \zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2) \rangle$.
(Replacing the third generator $\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2)$ in `main.tex` line 813 with
$\zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2)$; see `Papers/arxiv-2403.18075/README.md`,
`## Formalization Notes`, Section 2.) -/
theorem fmtvSubspace_five_eq_span :
    fmtvSubspace 5 =
      Submodule.span ℚ ({bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
        finiteEulerSum [.neg 1, .neg 2, .pos 2]} : Set KanekoZagierRing) := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertFive [2, 3, 4] fmtvTVecs5 fmtvWitTG5 fmtvWitGT5
    (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil]
  rw [map_unitVecZ_intVecEval (fesGens 5) 5 (by simp [fesGens_def]) (k := 2)
      (by simp [fesGens_def]),
    map_unitVecZ_intVecEval (fesGens 5) 5 (by simp [fesGens_def]) (k := 3)
      (by simp [fesGens_def]),
    map_unitVecZ_intVecEval (fesGens 5) 5 (by simp [fesGens_def]) (k := 4)
      (by simp [fesGens_def])]
  simp only [fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; ext x; simp

/-- **Theorem 3.13** (`thm:FMTVbasis`, $w = 6$):
$\mathsf{FMTV}_6 = \langle \beta_3^2, \mathtt{q}_2\beta_5,
  \zeta_{\mathcal{A}}(\bar{1}, 2, 1, 2) \rangle$. -/
theorem fmtvSubspace_six_eq_span :
    fmtvSubspace 6 =
      Submodule.span ℚ ({bernoulliKanekoZagier 3 ^ 2,
        fermatQuotientTwo * bernoulliKanekoZagier 5,
        finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2]} : Set KanekoZagierRing) := by
  rw [fmtvSubspace_eq_span_unitVecs_of_cert fesCertSix [2, 3, 6] fmtvTVecs6 fmtvWitTG6 fmtvWitGT6
    (by decide) (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil]
  rw [map_unitVecZ_intVecEval (fesGens 6) 8 (by simp [fesGens_def]) (k := 2)
      (by simp [fesGens_def]),
    map_unitVecZ_intVecEval (fesGens 6) 8 (by simp [fesGens_def]) (k := 3)
      (by simp [fesGens_def]),
    map_unitVecZ_intVecEval (fesGens 6) 8 (by simp [fesGens_def]) (k := 6)
      (by simp [fesGens_def])]
  simp only [fesGens_def, List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; ext x; simp

private lemma finrank_span_list_le (L : List KanekoZagierRing) :
    Module.finrank ℚ (Submodule.span ℚ ({x | x ∈ L} : Set KanekoZagierRing)) ≤ L.length := by
  classical
  have hcoe : ((L.toFinset : Finset KanekoZagierRing) : Set KanekoZagierRing) =
      {x | x ∈ L} := by
    ext x; simp
  rw [← hcoe]
  exact (finrank_span_finset_le_card _).trans (List.toFinset_card_le L)

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FMTV}_1 \le 1$. -/
theorem finrank_fmtvSubspace_one_le : Module.finrank ℚ (fmtvSubspace 1) ≤ 1 := by
  rw [fmtvSubspace_one_eq_span, show ({fermatQuotientTwo} : Set KanekoZagierRing) =
    {x | x ∈ [fermatQuotientTwo]} by ext; simp]
  exact finrank_span_list_le [fermatQuotientTwo]

/-- Exact dimension $\dim_{\mathbb{Q}} \mathsf{FMTV}_2 = 0$. -/
theorem finrank_fmtvSubspace_two_eq_zero : Module.finrank ℚ (fmtvSubspace 2) = 0 := by
  rw [fmtvSubspace_two_eq_bot, finrank_bot]

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FMTV}_3 \le 1$. -/
theorem finrank_fmtvSubspace_three_le : Module.finrank ℚ (fmtvSubspace 3) ≤ 1 := by
  rw [fmtvSubspace_three_eq_span, show ({bernoulliKanekoZagier 3} : Set KanekoZagierRing) =
    {x | x ∈ [bernoulliKanekoZagier 3]} by ext; simp]
  exact finrank_span_list_le [bernoulliKanekoZagier 3]

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FMTV}_4 \le 2$. -/
theorem finrank_fmtvSubspace_four_le : Module.finrank ℚ (fmtvSubspace 4) ≤ 2 := by
  rw [fmtvSubspace_four_eq_span, show ({fermatQuotientTwo * bernoulliKanekoZagier 3,
    finiteEulerSum [.pos 1, .neg 3]} : Set KanekoZagierRing) =
      {x | x ∈ [fermatQuotientTwo * bernoulliKanekoZagier 3,
        finiteEulerSum [.pos 1, .neg 3]]} by ext; simp]
  exact finrank_span_list_le _

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FMTV}_5 \le 3$. -/
theorem finrank_fmtvSubspace_five_le : Module.finrank ℚ (fmtvSubspace 5) ≤ 3 := by
  rw [fmtvSubspace_five_eq_span, show ({bernoulliKanekoZagier 5,
    finiteEulerSum [.neg 1, .pos 2, .pos 2],
    finiteEulerSum [.neg 1, .neg 2, .pos 2]} : Set KanekoZagierRing) =
      {x | x ∈ [bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
        finiteEulerSum [.neg 1, .neg 2, .pos 2]]} by ext; simp]
  exact finrank_span_list_le _

/-- Dimension upper bound $\dim_{\mathbb{Q}} \mathsf{FMTV}_6 \le 3$. -/
theorem finrank_fmtvSubspace_six_le : Module.finrank ℚ (fmtvSubspace 6) ≤ 3 := by
  rw [fmtvSubspace_six_eq_span, show ({bernoulliKanekoZagier 3 ^ 2,
    fermatQuotientTwo * bernoulliKanekoZagier 5,
    finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2]} : Set KanekoZagierRing) =
      {x | x ∈ [bernoulliKanekoZagier 3 ^ 2, fermatQuotientTwo * bernoulliKanekoZagier 5,
        finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2]]} by ext; simp]
  exact finrank_span_list_le _

/-- **Weight-4 Example** (`main.tex` line 800):
$T_{\mathcal{A}}(1, 1, 2) = -\frac{1}{8}\zeta_{\mathcal{A}}(1, \bar{3}) -
  \frac{21}{16}\mathtt{q}_2\beta_3$. -/
theorem finiteMultipleT_one_one_two :
    finiteMultipleT [1, 1, 2] =
      (-1 / 8 : ℚ) • finiteEulerSum [.pos 1, .neg 3] +
        (-21 / 16 : ℚ) • (fermatQuotientTwo * bernoulliKanekoZagier 3) := by
  have hvec : evalIntExprToVec sTree4 cTree4 xTree4 6 32 54 3
      (fmtvSignIntExpr [1, 1, 2]) = some [0, -252, -24] := by decide
  obtain ⟨_, hev⟩ := evalIntExprToVec_sound fesCertFour (fmtvSignIntExpr [1, 1, 2]) hvec
  rw [intExprEval_fmtvSignIntExpr, smul_smul] at hev
  change ((24 : ℚ) * (2 : ℚ) ^ 3) • finiteMultipleT [1, 1, 2] =
      intVecEval (fesGens 4) [0, -252, -24] at hev
  simp only [intVecEval_cons, intVecEval_nil_right, fesGens_def, add_zero, Int.cast_zero,
    zero_smul, zero_add] at hev
  have hmul := congrArg (((192 : ℚ)⁻¹) • ·) hev
  have hc0 : (192 : ℚ) ≠ 0 := by norm_num
  have h192 : ((24 : ℚ) * (2 : ℚ) ^ 3) = 192 := by norm_num
  rw [h192, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_add, smul_smul, smul_smul] at hmul
  rw [hmul]; norm_num; module

/-- Weight-5 reduction of $\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2)$ in terms of the weight-5 FES
generating set:
$\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2) = -\frac{9}{8}\mathtt{q}_2^2\beta_3 + \frac{125}{64}\beta_5 -
  \frac{3}{8}\zeta_{\mathcal{A}}(\bar{1}, 2, 2) -
  \frac{1}{8}\zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2)$. -/
theorem finiteEulerSum_neg_one_one_one_two :
    finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 2] =
      (-9 / 8 : ℚ) • (fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3) +
        (125 / 64 : ℚ) • bernoulliKanekoZagier 5 +
        (-3 / 8 : ℚ) • finiteEulerSum [.neg 1, .pos 2, .pos 2] +
        (-1 / 8 : ℚ) • finiteEulerSum [.neg 1, .neg 2, .pos 2] := by
  have hvec : evalIntExprToVec sTree5 cTree5 xTree5 8 128 162 5
      [(1, [.neg 1, .pos 1, .pos 1, .pos 2])] = some [0, -4320, 7500, -1440, -480] := by
    decide
  obtain ⟨_, hev⟩ := evalIntExprToVec_sound fesCertFive
    [(1, [.neg 1, .pos 1, .pos 1, .pos 2])] hvec
  rw [intExprEval_cons, intExprEval_nil, add_zero, Int.cast_one, one_smul] at hev
  simp only [intVecEval_cons, intVecEval_nil_right, fesGens_def, add_zero, Int.cast_zero,
    zero_smul, zero_add] at hev
  have hmul := congrArg (((3840 : ℚ)⁻¹) • ·) hev
  have hc0 : (3840 : ℚ) ≠ 0 := by norm_num
  rw [Int.cast_ofNat, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_add, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul] at hmul
  rw [hmul]; norm_num; module

/-- Repaired weight-5 formula (`main.tex` line 801):
$T_{\mathcal{A}}(1, 2, 2) = -\frac{105}{256}\beta_5 -
  \frac{1}{8}\zeta_{\mathcal{A}}(\bar{1}, 2, 2) -
  \frac{3}{8}\zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2)$. -/
theorem finiteMultipleT_one_two_two_repaired :
    finiteMultipleT [1, 2, 2] =
      (-105 / 256 : ℚ) • bernoulliKanekoZagier 5 +
        (-1 / 8 : ℚ) • finiteEulerSum [.neg 1, .pos 2, .pos 2] +
        (-3 / 8 : ℚ) • finiteEulerSum [.neg 1, .neg 2, .pos 2] := by
  have hvec : evalIntExprToVec sTree5 cTree5 xTree5 8 128 162 5
      (fmtvSignIntExpr [1, 2, 2]) = some [0, 0, -12600, -3840, -11520] := by decide
  obtain ⟨_, hev⟩ := evalIntExprToVec_sound fesCertFive (fmtvSignIntExpr [1, 2, 2]) hvec
  rw [intExprEval_fmtvSignIntExpr, smul_smul] at hev
  change ((3840 : ℚ) * (2 : ℚ) ^ 3) • finiteMultipleT [1, 2, 2] =
      intVecEval (fesGens 5) [0, 0, -12600, -3840, -11520] at hev
  simp only [intVecEval_cons, intVecEval_nil_right, fesGens_def, add_zero, Int.cast_zero,
    zero_smul, zero_add] at hev
  have hmul := congrArg (((30720 : ℚ)⁻¹) • ·) hev
  have hc0 : (30720 : ℚ) ≠ 0 := by norm_num
  have h30720 : ((3840 : ℚ) * (2 : ℚ) ^ 3) = 30720 := by norm_num
  rw [h30720, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul] at hmul
  rw [hmul]; norm_num; module

/-- Equivalent repaired weight-5 formula solving for $\zeta_{\mathcal{A}}(\bar{1}, \bar{2}, 2)$
in terms of $\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2)$ (`main.tex` line 801):
$T_{\mathcal{A}}(1, 2, 2) = -\frac{1605}{256}\beta_5 +
  \frac{27}{8}\mathtt{q}_2^2\beta_3 + \zeta_{\mathcal{A}}(\bar{1}, 2, 2) +
  3\zeta_{\mathcal{A}}(\bar{1}, 1, 1, 2)$. -/
theorem finiteMultipleT_one_two_two_eq_z1112 :
    finiteMultipleT [1, 2, 2] =
      (-1605 / 256 : ℚ) • bernoulliKanekoZagier 5 +
        (27 / 8 : ℚ) • (fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3) +
        finiteEulerSum [.neg 1, .pos 2, .pos 2] +
        (3 : ℚ) • finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 2] := by
  rw [finiteMultipleT_one_two_two_repaired, finiteEulerSum_neg_one_one_one_two]
  module

private def enumDescLists : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | M + 1, d + 1 =>
      (enumDescLists M (d + 1)) ++
        if 1 ≤ M then (enumDescLists M d).map (M :: ·) else []

private lemma mem_enumDescLists_iff :
    ∀ (M d : ℕ) (l : List ℕ),
      l ∈ enumDescLists M d ↔
        l.length = d ∧ l.Pairwise (· > ·) ∧ ∀ x ∈ l, 0 < x ∧ x < M
  | M, 0, l => by
      simp only [enumDescLists, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hl, _⟩; exact List.eq_nil_of_length_eq_zero hl
  | 0, d + 1, l => by
      simp only [enumDescLists, List.not_mem_nil, false_iff]
      rintro ⟨hl, _, hmem⟩
      cases l with
      | nil => simp at hl
      | cons x xs => have := (hmem x List.mem_cons_self).2; omega
  | M + 1, d + 1, l => by
      dsimp only [enumDescLists]
      simp only [List.mem_append]
      constructor
      · intro h
        rcases h with h1 | h2
        · obtain ⟨hl, hpw, hb⟩ := (mem_enumDescLists_iff M (d + 1) l).mp h1
          exact ⟨hl, hpw, fun x hx ↦ ⟨(hb x hx).1, by have := (hb x hx).2; omega⟩⟩
        · by_cases hM : 1 ≤ M
          · simp only [hM, ↓reduceIte, List.mem_map] at h2
            rcases h2 with ⟨xs, hxs, rfl⟩
            obtain ⟨hl, hpw, hb⟩ := (mem_enumDescLists_iff M d xs).mp hxs
            refine ⟨by simp [hl], List.pairwise_cons.mpr ⟨fun y hy ↦ (hb y hy).2, hpw⟩, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with hxm | hmem
            · rw [hxm]; exact ⟨hM, Nat.lt_succ_self M⟩
            · exact ⟨(hb x hmem).1, by have := (hb x hmem).2; omega⟩
          · simp [hM] at h2
      · rintro ⟨hl, hpw, hb⟩
        cases l with
        | nil => simp at hl
        | cons a xs =>
          obtain ⟨ha0, haM⟩ := hb a List.mem_cons_self
          have hpw' := List.pairwise_cons.mp hpw
          by_cases ham : a < M
          · left
            refine (mem_enumDescLists_iff M (d + 1) (a :: xs)).mpr ⟨hl, hpw, ?_⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact ⟨ha0, ham⟩
            · exact ⟨(hb x (List.mem_cons_of_mem _ hmem)).1, by have := hpw'.1 x hmem; omega⟩
          · have ha_eq : a = M := by omega
            have hM1 : 1 ≤ M := by omega
            right
            simp only [hM1, ↓reduceIte, List.mem_map]
            refine ⟨xs, (mem_enumDescLists_iff M d xs).mpr
              ⟨by simp only [List.length_cons] at hl; omega, hpw'.2, ?_⟩,
              by simp [ha_eq]⟩
            intro x hx
            exact ⟨(hb x (List.mem_cons_of_mem _ hx)).1, by have := hpw'.1 x hx; omega⟩

private lemma enumDescLists_nodup : ∀ (M d : ℕ), (enumDescLists M d).Nodup
  | _, 0 => by simp [enumDescLists]
  | 0, _ + 1 => by simp [enumDescLists]
  | M + 1, d + 1 => by
      dsimp only [enumDescLists]
      refine List.nodup_append.mpr ⟨enumDescLists_nodup M (d + 1), ?_, ?_⟩
      · split_ifs
        · exact (enumDescLists_nodup M d).map fun _ _ h ↦ (List.cons.inj h).2
        · exact List.nodup_nil
      · intro l hl1 y hly
        by_cases hM : 1 ≤ M
        · simp only [hM, ↓reduceIte, List.mem_map] at hly
          rcases hly with ⟨xs, _, rfl⟩
          intro heq
          subst heq
          have hlt := ((mem_enumDescLists_iff M (d + 1) (M :: xs)).mp hl1).2.2 M
            List.mem_cons_self
          omega
        · simp [hM] at hly

private lemma sum_descBoundedTuple_eq_enumDescLists {K : Type*} [AddCommMonoid K]
    (M d : ℕ) (h : List ℕ → K) :
    (∑ n : DescBoundedTuple M d, h (List.ofFn n.1)) = ((enumDescLists M d).map h).sum := by
  classical
  have hnodup := enumDescLists_nodup M d
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun n _ ↦ List.ofFn n.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro n _
    rw [List.mem_toFinset, mem_enumDescLists_iff]
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact n.2.1 hij
    · intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      exact n.2.2 j
  · intro n₁ _ n₂ _ heq
    apply Subtype.ext
    funext j
    have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) heq
    simpa [List.getElem?_ofFn, j.isLt] using hget
  · intro l hl
    rw [List.mem_toFinset, mem_enumDescLists_iff] at hl
    rcases hl with ⟨hlen, hpw, hb⟩
    let n : DescBoundedTuple M d :=
      ⟨fun j ↦ l[j.1]'(hlen ▸ j.2),
       fun i j hij ↦ (List.pairwise_iff_getElem.mp hpw) i.1 j.1
         (hlen ▸ i.2) (hlen ▸ j.2) hij,
       fun j ↦ hb _ (List.getElem_mem _)⟩
    refine ⟨n, Finset.mem_univ n, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    simp [n]

private lemma list_getD_ofFn {d : ℕ} (f : Fin d → ℕ) (j : Fin d) :
    (List.ofFn f).getD j.1 0 = f j := by
  simp [List.getD, j.isLt]

private lemma descTruncatedMultipleT_eq_enumDescLists (p : ℕ) [Fact p.Prime] (s : List ℕ) :
    descTruncatedMultipleT (ZMod p) p s =
      ((enumDescLists p s.length).map fun l ↦
        if (List.finRange s.length).all (fun j ↦ l.getD j.1 0 % 2 == (s.length - j.1) % 2) then
          ∏ j : Fin s.length, (((l.getD j.1 0 : ZMod p) ^ s[j])⁻¹)
        else 0).sum := by
  rw [descTruncatedMultipleT_def, Finset.sum_filter]
  have hsub : (∑ n : DescBoundedTuple p s.length,
      if IsMultipleTParity n.1 then ∏ j : Fin s.length, (((n.1 j : ZMod p) ^ s[j])⁻¹) else 0) =
      ∑ n : DescBoundedTuple p s.length,
        if ((List.finRange s.length).all
            fun j ↦ (List.ofFn n.1).getD j.1 0 % 2 == (s.length - j.1) % 2) = true then
          ∏ j : Fin s.length, ((((List.ofFn n.1).getD j.1 0 : ZMod p) ^ s[j])⁻¹)
        else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hiff : IsMultipleTParity n.1 ↔
        (List.finRange s.length).all
          (fun j ↦ (List.ofFn n.1).getD j.1 0 % 2 == (s.length - j.1) % 2) = true := by
      rw [IsMultipleTParity_def, List.all_eq_true]
      refine ⟨fun h j _ ↦ ?_, fun h j ↦ ?_⟩
      · simp only [list_getD_ofFn, beq_iff_eq]
        exact h j
      · have hj := h j (List.mem_finRange j)
        simp only [list_getD_ofFn, beq_iff_eq] at hj
        exact hj
    by_cases h1 : IsMultipleTParity n.1
    · have h2 : ((List.finRange s.length).all
          fun j ↦ (List.ofFn n.1).getD j.1 0 % 2 == (s.length - j.1) % 2) = true := hiff.mp h1
      simp only [h1, h2, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [list_getD_ofFn]
    · have h2 : ((List.finRange s.length).all
          fun j ↦ (List.ofFn n.1).getD j.1 0 % 2 == (s.length - j.1) % 2) = false :=
        Bool.eq_false_iff.mpr (mt hiff.mpr h1)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  rw [hsub]
  exact sum_descBoundedTuple_eq_enumDescLists p s.length fun l ↦
    if (List.finRange s.length).all (fun j ↦ l.getD j.1 0 % 2 == (s.length - j.1) % 2) then
      ∏ j : Fin s.length, (((l.getD j.1 0 : ZMod p) ^ s[j])⁻¹)
    else 0

private lemma descTruncatedEulerSum_eq_enumDescLists (p : ℕ) [Fact p.Prime]
    (s : List SignedIndex) :
    descTruncatedEulerSum (ZMod p) p s =
      ((enumDescLists p s.length).map fun l ↦
        ∏ j : Fin s.length,
          ((signedIndexRingSign (ZMod p) s[j]) ^ (l.getD j.1 0)) /
            ((l.getD j.1 0 : ZMod p) ^ (s[j].abs : ℕ))).sum := by
  rw [descTruncatedEulerSum_def]
  have heq : (∑ n : DescBoundedTuple p s.length,
      ∏ j : Fin s.length,
        ((signedIndexRingSign (ZMod p) s[j]) ^ (n.1 j)) /
          ((n.1 j : ZMod p) ^ (s[j].abs : ℕ))) =
      ∑ n : DescBoundedTuple p s.length,
        ∏ j : Fin s.length,
          ((signedIndexRingSign (ZMod p) s[j]) ^ ((List.ofFn n.1).getD j.1 0)) /
            (((List.ofFn n.1).getD j.1 0 : ZMod p) ^ (s[j].abs : ℕ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [list_getD_ofFn]
  rw [heq]
  exact sum_descBoundedTuple_eq_enumDescLists p s.length fun l ↦
    ∏ j : Fin s.length,
      ((signedIndexRingSign (ZMod p) s[j]) ^ (l.getD j.1 0)) /
        ((l.getD j.1 0 : ZMod p) ^ (s[j].abs : ℕ))

private lemma bernoulli_four_eq_rat : _root_.bernoulli 4 = -1 / 30 := by
  have hs := _root_.sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)] at hs
  norm_num [Nat.choose] at hs
  linarith

private def mod7InvNat (n : ℕ) : ℕ :=
  match n % 7 with
  | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 0

private lemma zmod7_natCast_inv_fin :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∀ m : Fin 7, ((m.1 : ZMod 7)⁻¹) = (mod7InvNat m.1 : ZMod 7) := by
  intro _ m
  fin_cases m <;> dsimp [mod7InvNat]
  · simp
  · simp
  all_goals exact inv_eq_of_mul_eq_one_right (by decide)

private lemma zmod7_natCast_inv (n : ℕ) : ((n : ZMod 7)⁻¹) = (mod7InvNat n : ZMod 7) := by
  have h := zmod7_natCast_inv_fin ⟨n % 7, Nat.mod_lt n (by decide)⟩
  rw [ZMod.natCast_mod] at h
  dsimp only [mod7InvNat] at h ⊢
  rwa [Nat.mod_eq_of_lt (Nat.mod_lt n (by decide))] at h

private lemma list_sum_map_intCast {R : Type*} [Ring R] (f : List ℕ → ℤ) (L : List (List ℕ)) :
    (L.map fun l ↦ (f l : R)).sum = ((L.map f).sum : R) := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private def fmtvSevenT122Term (l : List ℕ) : ℤ :=
  if l.getD 0 0 % 2 == 1 && l.getD 1 0 % 2 == 0 && l.getD 2 0 % 2 == 1 then
    ((mod7InvNat (l.getD 0 0) * mod7InvNat (l.getD 1 0 ^ 2) * mod7InvNat (l.getD 2 0 ^ 2) : ℕ) :
      ℤ)
  else 0

private def fmtvSevenZ1112Term (l : List ℕ) : ℤ :=
  (-1 : ℤ) ^ l.getD 0 0 * (mod7InvNat (l.getD 0 0) : ℤ) * (mod7InvNat (l.getD 1 0) : ℤ) *
    (mod7InvNat (l.getD 2 0) : ℤ) * (mod7InvNat (l.getD 3 0 ^ 2) : ℤ)

private lemma descTruncatedMultipleT_seven_one_two_two :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    descTruncatedMultipleT (ZMod 7) 7 [1, 2, 2] =
      (((enumDescLists 7 3).map fmtvSevenT122Term).sum : ZMod 7) := by
  intro
  rw [descTruncatedMultipleT_eq_enumDescLists 7 [1, 2, 2]]
  have hfr : List.finRange [1, 2, 2].length = [0, 1, 2] := by decide
  have hterm : ∀ l : List ℕ,
      (if (List.finRange [1, 2, 2].length).all
          (fun j ↦ l.getD j.1 0 % 2 == ([1, 2, 2].length - j.1) % 2) then
        ∏ j : Fin [1, 2, 2].length, (((l.getD j.1 0 : ZMod 7) ^ [1, 2, 2][j])⁻¹)
      else (0 : ZMod 7)) = (fmtvSevenT122Term l : ZMod 7) := by
    intro l; rw [hfr]
    change (if ([0, 1, 2] : List (Fin 3)).all (fun j ↦ l.getD j.1 0 % 2 == (3 - j.1) % 2) = true
      then ∏ j : Fin 3, (((l.getD j.1 0 : ZMod 7) ^ ([1, 2, 2] : List ℕ)[j])⁻¹)
      else (0 : ZMod 7)) = _
    simp only [List.all_cons, List.all_nil, Bool.and_true, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.sub_zero, Fin.prod_univ_three, Fin.isValue, Fin.getElem_fin,
      List.getElem_cons_zero, List.getElem_cons_succ, pow_one, show 3 % 2 = 1 from rfl,
      show (3 - 1) % 2 = 0 from rfl]
    by_cases hc :
        ((l.getD 0 0 % 2 == 1) && ((l.getD 1 0 % 2 == 0) && (l.getD 2 0 % 2 == 1))) = true
    · have hc' :
          ((l.getD 0 0 % 2 == 1 && l.getD 1 0 % 2 == 0) && l.getD 2 0 % 2 == 1) = true := by
        simpa [Bool.and_assoc] using hc
      simp only [hc, hc', fmtvSevenT122Term, ↓reduceIte]
      rw [← Nat.cast_pow (l.getD 1 0) 2, ← Nat.cast_pow (l.getD 2 0) 2,
        zmod7_natCast_inv, zmod7_natCast_inv, zmod7_natCast_inv]
      push_cast; rfl
    · have hcf :
          ((l.getD 0 0 % 2 == 1) && ((l.getD 1 0 % 2 == 0) && (l.getD 2 0 % 2 == 1))) = false :=
        Bool.eq_false_iff.mpr hc
      have hcf' :
          ((l.getD 0 0 % 2 == 1 && l.getD 1 0 % 2 == 0) && l.getD 2 0 % 2 == 1) = false := by
        simpa [Bool.and_assoc] using hcf
      simp only [hcf, hcf', Bool.false_eq_true, fmtvSevenT122Term, ↓reduceIte, Int.cast_zero]
  simp_rw [hterm]
  exact list_sum_map_intCast fmtvSevenT122Term (enumDescLists 7 3)

private lemma descTruncatedEulerSum_seven_neg_one_one_one_two :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    descTruncatedEulerSum (ZMod 7) 7 [.neg 1, .pos 1, .pos 1, .pos 2] =
      (((enumDescLists 7 4).map fmtvSevenZ1112Term).sum : ZMod 7) := by
  intro
  rw [descTruncatedEulerSum_eq_enumDescLists 7 [.neg 1, .pos 1, .pos 1, .pos 2]]
  have hterm : ∀ l : List ℕ,
      (∏ j : Fin ([SignedIndex.neg 1, .pos 1, .pos 1, .pos 2] : List SignedIndex).length,
        ((signedIndexRingSign (ZMod 7)
            ([SignedIndex.neg 1, .pos 1, .pos 1, .pos 2] : List SignedIndex)[j]) ^
            (l.getD j.1 0)) /
          ((l.getD j.1 0 : ZMod 7) ^
            (([SignedIndex.neg 1, .pos 1, .pos 1, .pos 2] : List SignedIndex)[j].abs : ℕ))) =
        (fmtvSevenZ1112Term l : ZMod 7) := by
    intro l
    change (∏ j : Fin 4,
        ((signedIndexRingSign (ZMod 7)
            ([SignedIndex.neg 1, .pos 1, .pos 1, .pos 2] : List SignedIndex)[j]) ^
            (l.getD j.1 0)) /
          ((l.getD j.1 0 : ZMod 7) ^
            (([SignedIndex.neg 1, .pos 1, .pos 1, .pos 2] : List SignedIndex)[j].abs : ℕ))) = _
    simp only [Fin.prod_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ, signedIndexRingSign_def, SignedIndex.neg_abs, SignedIndex.pos_abs,
      PNat.val_ofNat, pow_one, one_pow, div_eq_mul_inv, one_mul]
    rw [← Nat.cast_pow (l.getD 3 0) 2,
      zmod7_natCast_inv, zmod7_natCast_inv, zmod7_natCast_inv, zmod7_natCast_inv]
    simp only [fmtvSevenZ1112Term]; push_cast; rfl
  simp_rw [hterm]
  exact list_sum_map_intCast fmtvSevenZ1112Term (enumDescLists 7 4)

/-- Concrete prime-$7$ counterexample refuting the literal displayed formula for
$T_{\mathcal{A}}(1, 2, 2)$ in `main.tex` line 801 (`arXiv:2403.18075v1`): at $p = 7$,
$T_7(1, 2, 2) \equiv 6 \pmod 7$ while the literal right-hand side evaluates to $4 \pmod 7$. -/
theorem finiteMultipleT_one_two_two_literal_false_at_prime_seven :
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    descTruncatedMultipleT (ZMod 7) 7 [1, 2, 2] ≠
      ((-1605 / 256 : ℚ) : ZMod 7) * ((_root_.bernoulli (7 - 5) : ZMod 7) / (5 : ZMod 7)) +
        ((9 / 2 : ℚ) : ZMod 7) * ((((2 ^ (7 - 1) - 1) / 7 : ℕ) : ZMod 7) ^ 2) *
          ((_root_.bernoulli (7 - 3) : ZMod 7) / (3 : ZMod 7)) +
        (3 : ZMod 7) *
          descTruncatedEulerSum (ZMod 7) 7 [.neg 1, .pos 1, .pos 1, .pos 2] := by
  intro
  rw [descTruncatedMultipleT_seven_one_two_two, descTruncatedEulerSum_seven_neg_one_one_one_two,
    show 7 - 5 = 2 from rfl, show 7 - 3 = 4 from rfl, _root_.bernoulli_two, bernoulli_four_eq_rat]
  simp only [ratCast_zmod_eq_num_mul_den_inv]
  rw [show (-1605 / 256 : ℚ).num = -1605 by norm_num,
    show (-1605 / 256 : ℚ).den = 256 by norm_num,
    show (6⁻¹ : ℚ).num = 1 by norm_num, show (6⁻¹ : ℚ).den = 6 by norm_num,
    show (9 / 2 : ℚ).num = 9 by norm_num, show (9 / 2 : ℚ).den = 2 by norm_num,
    show (-1 / 30 : ℚ).num = -1 by norm_num, show (-1 / 30 : ℚ).den = 30 by norm_num,
    show (2 ^ (7 - 1) - 1) / 7 = 9 from rfl,
    div_eq_mul_inv (_ : ZMod 7) (5 : ZMod 7), div_eq_mul_inv (_ : ZMod 7) (3 : ZMod 7),
    show (5 : ZMod 7) = ((5 : ℕ) : ZMod 7) from rfl,
    show (3 : ZMod 7) = ((3 : ℕ) : ZMod 7) from rfl,
    zmod7_natCast_inv 256, zmod7_natCast_inv 6, zmod7_natCast_inv 5,
    zmod7_natCast_inv 2, zmod7_natCast_inv 30, zmod7_natCast_inv 3]
  intro heq
  have h0 : ((((enumDescLists 7 3).map fmtvSevenT122Term).sum -
      (((-1605 : ℤ) * (mod7InvNat 256 : ℤ)) *
          ((1 : ℤ) * (mod7InvNat 6 : ℤ) * (mod7InvNat 5 : ℤ)) +
        ((9 : ℤ) * (mod7InvNat 2 : ℤ)) * ((9 : ℤ) ^ 2) *
          (((-1 : ℤ) * (mod7InvNat 30 : ℤ)) * (mod7InvNat 3 : ℤ)) +
        (3 : ℤ) * ((enumDescLists 7 4).map fmtvSevenZ1112Term).sum) : ℤ) : ZMod 7) = 0 := by
    push_cast; exact sub_eq_zero.mpr heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact absurd h0 (by decide)

end LowWeightFMTVValues

end Papers.arxiv_2403_18075
