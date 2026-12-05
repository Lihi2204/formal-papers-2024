module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13555.Representations

/-!
# Counterexamples to Statement Discrepancies in Section 5 of `arXiv:2410.13555v1`

Compiling numerical counterexamples on the canonical ternary polygonal representation counts
(`rT`, `T`, `Rt`, `Rp`, `tP`, `tG`, `rG`, `Tg`, `rtg`, `tpg`, `Rg`, `rP`, `rpg`) refuting all 16
printed statement discrepancies in Section 5 of `pro-3theta-repers.tex` (`arXiv:2410.13555v1`).
Every finite representation count is evaluated directly from `repCount` via tight finite-search
bounds and verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_13555.erratum_athm1_remark_L891`: refutes line 891 ($N = 0$: $1 \ne 4$).
* `Papers.arxiv_2410_13555.erratum_athm11_L1129`, `erratum_athm11_L1130`: lines 1129–1130.
* `Papers.arxiv_2410_13555.erratum_aathm3_L1179`, `erratum_aathm3_L1186`,
  `erratum_aathm3_L1190`, `erratum_aathm3_L1191`, `erratum_aathm3_L1193`,
  `erratum_aathm3_L1194`: refute lines 1179, 1186, 1190, 1191, 1193, and 1194 of Theorem 5.15.
* `Papers.arxiv_2410_13555.erratum_thm1203_L1206`, `erratum_thm1203_L1215`,
  `erratum_thm1203_L1216`: refute lines 1206, 1215, and 1216 of Theorem 5.16.
* `Papers.arxiv_2410_13555.erratum_aathm71_L1223`: refutes lines 1223 and 1225 ($N = 0$).
* `Papers.arxiv_2410_13555.erratum_aathm18_L1270`, `erratum_aathm18_L1273`,
  `erratum_aathm18_L1279`: refute lines 1270, 1273, and 1279 of Theorem 5.18.

## Source correspondence

* `pro-3theta-repers.tex`: Section 5,
  lines 891, 1129–1130, 1179, 1186, 1190–1191, 1193–1194, 1206, 1215–1216, 1223–1225, 1270, 1273,
  and 1279.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

/-! ### Private Two-List Finite-Bound Evaluators for `repCount` -/

private def sqFast (x : ℤ) : ℕ := x.natAbs * x.natAbs
private def triFast (n : ℕ) : ℕ := n * (n + 1) / 2
private def pentFast (x : ℤ) : ℕ := (x * (3 * x + 1) / 2).toNat
private def octFast (x : ℤ) : ℕ := (x * (3 * x + 2)).toNat

private lemma sqFast_eq : sqFast = sqVal := by ext x; simp [sqFast, sqVal_def, sq]
private lemma triFast_eq : triFast = triVal := by ext n; simp [triFast, triVal_eq]
private lemma pentFast_eq : pentFast = pentVal := by
  ext x; rw [← Int.ofNat_inj, pentVal_eq, pentFast, Int.toNat_of_nonneg]
  rw [← pentVal_eq]; exact Int.natCast_nonneg _
private lemma octFast_eq : octFast = octVal := by
  ext x; rw [← Int.ofNat_inj, octVal_eq, octFast, Int.toNat_of_nonneg]
  rw [← octVal_eq]; exact Int.natCast_nonneg _

private def listCount {σ₁ σ₂ σ₃ : Type*} (L₁ : List σ₁) (L₂ : List σ₂) (L₃ : List σ₃)
    (f₁ : σ₁ → ℕ) (f₂ : σ₂ → ℕ) (f₃ : σ₃ → ℕ) (a₁ a₂ a₃ N : ℕ) : ℕ :=
  (L₁.map fun x ↦ (L₂.map fun y ↦
    let v := a₁ * f₁ x + a₂ * f₂ y
    if N < v then 0 else L₃.countP fun z ↦ v + a₃ * f₃ z == N).sum).sum

private lemma listCount_append {σ₁ σ₂ σ₃ : Type*} (A B : List σ₁) (L₂ : List σ₂) (L₃ : List σ₃)
    (f₁ : σ₁ → ℕ) (f₂ : σ₂ → ℕ) (f₃ : σ₃ → ℕ) (a₁ a₂ a₃ N : ℕ) :
    listCount (A ++ B) L₂ L₃ f₁ f₂ f₃ a₁ a₂ a₃ N =
      listCount A L₂ L₃ f₁ f₂ f₃ a₁ a₂ a₃ N + listCount B L₂ L₃ f₁ f₂ f₃ a₁ a₂ a₃ N := by
  rw [listCount, listCount, listCount, List.map_append, List.sum_append]

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (g : α → ℕ) : (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    have hx : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hl.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx, ih hl.2]

private lemma countP_eq_card_filter {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (v N : ℕ) (g : α → ℕ) :
    (l.countP fun z ↦ v + g z == N) = (l.toFinset.filter fun z ↦ v + g z = N).card := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    rw [List.nodup_cons] at hl
    have hzf : z ∉ zs.toFinset.filter (fun w ↦ v + g w = N) := by
      simp [List.mem_toFinset, hl.1]
    rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert, ih hl.2]
    by_cases h : v + g z = N
    · simp [h, Finset.card_insert_of_notMem hzf]
    · simp [h]

private lemma repCount_eq_listCount {σ₁ σ₂ σ₃ : Type*} [DecidableEq σ₁] [DecidableEq σ₂]
    [DecidableEq σ₃] {f₁ : σ₁ → ℕ} {f₂ : σ₂ → ℕ} {f₃ : σ₃ → ℕ}
    {L₁ : List σ₁} {L₂ : List σ₂} {L₃ : List σ₃}
    (hL₁ : L₁.Nodup) (hL₂ : L₂.Nodup) (hL₃ : L₃.Nodup)
    {a₁ a₂ a₃ N : ℕ}
    (h₁ : ∀ x, a₁ * f₁ x ≤ N → x ∈ L₁.toFinset)
    (h₂ : ∀ y, a₂ * f₂ y ≤ N → y ∈ L₂.toFinset)
    (h₃ : ∀ z, a₃ * f₃ z ≤ N → z ∈ L₃.toFinset) :
    repCount f₁ f₂ f₃ a₁ a₂ a₃ (N : ℤ) = listCount L₁ L₂ L₃ f₁ f₂ f₃ a₁ a₂ a₃ N := by
  have hset :
      { p : σ₁ × σ₂ × σ₃ | ((a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 : ℕ) : ℤ) = (N : ℤ) } =
        ↑((L₁.toFinset ×ˢ (L₂.toFinset ×ˢ L₃.toFinset)).filter
          fun p ↦ a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 = N) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Int.ofNat_inj, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product]
    exact ⟨fun hp ↦ ⟨⟨h₁ x (by omega), h₂ y (by omega), h₃ z (by omega)⟩, hp⟩, fun h ↦ h.2⟩
  rw [repCount_def, hset, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_product,
    listCount, list_sum_map_eq_finset_sum hL₁]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_product, list_sum_map_eq_finset_sum hL₂]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only
  split_ifs with hlt
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [countP_eq_card_filter hL₃ (a₁ * f₁ x + a₂ * f₂ y) N (fun z ↦ a₃ * f₃ z),
      Finset.card_filter]

private def intSpan (b : ℕ) : List ℤ :=
  (List.range (2 * b + 1)).map fun k : ℕ ↦ (k : ℤ) - (b : ℤ)

private lemma nodup_intSpan (b : ℕ) : (intSpan b).Nodup := by
  rw [intSpan, List.nodup_map_iff_inj_on List.nodup_range]
  intro x _ y _ h; omega

private lemma mem_toFinset_intSpan {b : ℕ} {x : ℤ} :
    x ∈ (intSpan b).toFinset ↔ -(b : ℤ) ≤ x ∧ x ≤ b := by
  simp only [intSpan, List.mem_toFinset, List.mem_map, List.mem_range]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  refine ⟨(x + b).toNat, by omega, by omega⟩

private lemma sq_mem_span {a N b : ℕ} (hb : N < a * (b + 1) ^ 2) :
    ∀ x : ℤ, a * sqFast x ≤ N → x ∈ (intSpan b).toFinset := by
  rw [sqFast_eq]; intro x hx; rw [mem_toFinset_intSpan]
  have hlt : x.natAbs < b + 1 := by
    by_contra hge
    have hpow : (b + 1) ^ 2 ≤ sqVal x := by
      rw [sqVal_def]; exact Nat.pow_le_pow_left (by omega) 2
    nlinarith
  omega

private lemma tri_mem_range {a N b : ℕ} (hb : 2 * N < a * b * (b + 1)) :
    ∀ n : ℕ, a * triFast n ≤ N → n ∈ (List.range b).toFinset := by
  rw [triFast_eq]; intro n hn; simp only [List.mem_toFinset, List.mem_range]
  rw [triVal_eq] at hn
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  by_contra hge
  have hle : b ≤ n := by omega
  have hprod : b * (b + 1) ≤ n * (n + 1) := Nat.mul_le_mul hle (by omega)
  have ha : a * (b * (b + 1)) ≤ a * (2 * (n * (n + 1) / 2)) := by
    rw [h2]; exact Nat.mul_le_mul_left a hprod
  linarith

private lemma quad_mem_span {a b : ℕ} {M x c : ℤ} (hc : 0 < c) (hc2 : c ≤ 2)
    (hle : (a : ℤ) * (x * (3 * x + c)) ≤ M)
    (hb : M < (a : ℤ) * ((b : ℤ) + 1) * (3 * (b : ℤ) + 3 - c))
    (ha0 : 0 < (a : ℤ)) : x ∈ (intSpan b).toFinset := by
  have hb0 : 0 ≤ (b : ℤ) := Int.natCast_nonneg b
  rw [mem_toFinset_intSpan]
  constructor
  · by_contra hlt; push Not at hlt
    have hx1 : x ≤ -((b : ℤ) + 1) := by omega
    have hq : ((b : ℤ) + 1) * (3 * (b : ℤ) + 3 - c) ≤ x * (3 * x + c) := by
      nlinarith [mul_nonneg (show 0 ≤ -x - ((b : ℤ) + 1) by omega)
        (show 0 ≤ -3 * x + 3 * (b : ℤ) + 3 - c by omega)]
    linarith [mul_le_mul_of_nonneg_left hq ha0.le]
  · by_contra hgt; push Not at hgt
    have hx1 : (b : ℤ) + 1 ≤ x := by omega
    have hq : ((b : ℤ) + 1) * (3 * (b : ℤ) + 3 - c) ≤ x * (3 * x + c) := by
      nlinarith [mul_nonneg (show 0 ≤ x - ((b : ℤ) + 1) by omega)
        (show 0 ≤ 3 * x + 3 * (b : ℤ) + 3 + c by omega)]
    linarith [mul_le_mul_of_nonneg_left hq ha0.le]

private lemma pos_of_lt_mul {m a k : ℕ} (h : m < a * k) : 0 < (a : ℤ) := by
  by_contra ha; push Not at ha; have : a = 0 := by omega
  subst this; simp at h

private lemma pent_mem_span {a N b : ℕ} (hb : 2 * N < a * (b + 1) * (3 * b + 2)) :
    ∀ x : ℤ, a * pentFast x ≤ N → x ∈ (intSpan b).toFinset := by
  rw [pentFast_eq]; intro x hx
  have h2 : 2 * (pentVal x : ℤ) = x * (3 * x + 1) := by
    rw [coe_pentVal, PaperLib.Nat.two_mul_genPolygonal]; ring
  have hx' : (a : ℤ) * (pentVal x : ℤ) ≤ (N : ℤ) := by exact_mod_cast hx
  refine quad_mem_span (c := 1) one_pos (by decide) (M := 2 * (N : ℤ)) ?_ ?_
    (pos_of_lt_mul (show 2 * N < a * ((b + 1) * (3 * b + 2)) by linarith))
  · linarith [show (a : ℤ) * (x * (3 * x + 1)) = 2 * ((a : ℤ) * (pentVal x : ℤ)) by
      rw [← h2]; ring]
  · have hb' : 2 * (N : ℤ) < (a : ℤ) * ((b : ℤ) + 1) * (3 * (b : ℤ) + 2) := by exact_mod_cast hb
    linarith

private lemma oct_mem_span {a N b : ℕ} (hb : N < a * (b + 1) * (3 * b + 1)) :
    ∀ x : ℤ, a * octFast x ≤ N → x ∈ (intSpan b).toFinset := by
  rw [octFast_eq]; intro x hx
  refine quad_mem_span (c := 2) (by decide) le_rfl (M := (N : ℤ)) ?_ ?_
    (pos_of_lt_mul (show N < a * ((b + 1) * (3 * b + 1)) by linarith))
  · rw [← octVal_eq x]; exact_mod_cast hx
  · have hb' : (N : ℤ) < (a : ℤ) * ((b : ℤ) + 1) * (3 * (b : ℤ) + 1) := by exact_mod_cast hb
    linarith

private lemma eval_T {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : 2 * N < a₁ * b₁ * (b₁ + 1) := by decide) (h₂ : 2 * N < a₂ * b₂ * (b₂ + 1) := by decide)
    (h₃ : 2 * N < a₃ * b₃ * (b₃ + 1) := by decide) (hv : listCount (List.range b₁)
      (List.range b₂) (List.range b₃) triFast triFast triFast a₁ a₂ a₃ N = v := by decide) :
    T a₁ a₂ a₃ (N : ℤ) = v := by
  rw [T_def, ← triFast_eq, repCount_eq_listCount List.nodup_range List.nodup_range
    List.nodup_range (tri_mem_range h₁) (tri_mem_range h₂) (tri_mem_range h₃), hv]

private lemma eval_Rt {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : N < a₂ * (b₂ + 1) ^ 2 := by decide)
    (h₃ : 2 * N < a₃ * b₃ * (b₃ + 1) := by decide) (hv : listCount (intSpan b₁) (intSpan b₂)
      (List.range b₃) sqFast sqFast triFast a₁ a₂ a₃ N = v := by decide) :
    Rt a₁ a₂ a₃ (N : ℤ) = v := by
  rw [Rt_def, ← sqFast_eq, ← triFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) List.nodup_range (sq_mem_span h₁) (sq_mem_span h₂) (tri_mem_range h₃), hv]

private lemma eval_Rp {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : N < a₂ * (b₂ + 1) ^ 2 := by decide)
    (h₃ : 2 * N < a₃ * (b₃ + 1) * (3 * b₃ + 2) := by decide) (hv : listCount (intSpan b₁)
      (intSpan b₂) (intSpan b₃) sqFast sqFast pentFast a₁ a₂ a₃ N = v := by decide) :
    Rp a₁ a₂ a₃ (N : ℤ) = v := by
  rw [Rp_def, ← sqFast_eq, ← pentFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) (nodup_intSpan b₃) (sq_mem_span h₁) (sq_mem_span h₂) (pent_mem_span h₃),
    hv]

private lemma eval_Rg {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : N < a₂ * (b₂ + 1) ^ 2 := by decide)
    (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide) (hv : listCount (intSpan b₁)
      (intSpan b₂) (intSpan b₃) sqFast sqFast octFast a₁ a₂ a₃ N = v := by decide) :
    Rg a₁ a₂ a₃ (N : ℤ) = v := by
  rw [Rg_def, ← sqFast_eq, ← octFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) (nodup_intSpan b₃) (sq_mem_span h₁) (sq_mem_span h₂) (oct_mem_span h₃), hv]

private lemma eval_Tg {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : 2 * N < a₁ * b₁ * (b₁ + 1) := by decide) (h₂ : 2 * N < a₂ * b₂ * (b₂ + 1) := by decide)
    (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide) (hv : listCount (List.range b₁)
      (List.range b₂) (intSpan b₃) triFast triFast octFast a₁ a₂ a₃ N = v := by decide) :
    Tg a₁ a₂ a₃ (N : ℤ) = v := by
  rw [Tg_def, ← triFast_eq, ← octFast_eq, repCount_eq_listCount List.nodup_range
    List.nodup_range (nodup_intSpan b₃) (tri_mem_range h₁) (tri_mem_range h₂) (oct_mem_span h₃),
    hv]

private lemma eval_rT {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : 2 * N < a₂ * b₂ * (b₂ + 1) := by decide)
    (h₃ : 2 * N < a₃ * b₃ * (b₃ + 1) := by decide) (hv : listCount (intSpan b₁) (List.range b₂)
      (List.range b₃) sqFast triFast triFast a₁ a₂ a₃ N = v := by decide) :
    rT a₁ a₂ a₃ (N : ℤ) = v := by
  rw [rT_def, ← sqFast_eq, ← triFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    List.nodup_range List.nodup_range (sq_mem_span h₁) (tri_mem_range h₂) (tri_mem_range h₃), hv]

private lemma eval_rP {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : 2 * N < a₂ * (b₂ + 1) * (3 * b₂ + 2) :=
      by decide) (h₃ : 2 * N < a₃ * (b₃ + 1) * (3 * b₃ + 2) := by decide)
    (hv : listCount (intSpan b₁) (intSpan b₂) (intSpan b₃) sqFast pentFast pentFast a₁ a₂ a₃ N =
      v := by decide) :
    rP a₁ a₂ a₃ (N : ℤ) = v := by
  rw [rP_def, ← sqFast_eq, ← pentFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) (nodup_intSpan b₃) (sq_mem_span h₁) (pent_mem_span h₂) (pent_mem_span h₃),
    hv]

private lemma eval_rG {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : N < a₂ * (b₂ + 1) * (3 * b₂ + 1) := by decide)
    (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide) (hv : listCount (intSpan b₁)
      (intSpan b₂) (intSpan b₃) sqFast octFast octFast a₁ a₂ a₃ N = v := by decide) :
    rG a₁ a₂ a₃ (N : ℤ) = v := by
  rw [rG_def, ← sqFast_eq, ← octFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) (nodup_intSpan b₃) (sq_mem_span h₁) (oct_mem_span h₂) (oct_mem_span h₃),
    hv]

private lemma eval_tP {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : 2 * N < a₁ * b₁ * (b₁ + 1) := by decide) (h₂ : 2 * N < a₂ * (b₂ + 1) * (3 * b₂ + 2) :=
      by decide) (h₃ : 2 * N < a₃ * (b₃ + 1) * (3 * b₃ + 2) := by decide)
    (hv : listCount (List.range b₁) (intSpan b₂) (intSpan b₃) triFast pentFast pentFast
      a₁ a₂ a₃ N = v := by decide) :
    tP a₁ a₂ a₃ (N : ℤ) = v := by
  rw [tP_def, ← triFast_eq, ← pentFast_eq, repCount_eq_listCount List.nodup_range
    (nodup_intSpan b₂) (nodup_intSpan b₃) (tri_mem_range h₁) (pent_mem_span h₂)
    (pent_mem_span h₃), hv]

private lemma eval_tG {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : 2 * N < a₁ * b₁ * (b₁ + 1) := by decide) (h₂ : N < a₂ * (b₂ + 1) * (3 * b₂ + 1) :=
      by decide) (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide)
    (hv : listCount (List.range b₁) (intSpan b₂) (intSpan b₃) triFast octFast octFast
      a₁ a₂ a₃ N = v := by decide) :
    tG a₁ a₂ a₃ (N : ℤ) = v := by
  rw [tG_def, ← triFast_eq, ← octFast_eq, repCount_eq_listCount List.nodup_range
    (nodup_intSpan b₂) (nodup_intSpan b₃) (tri_mem_range h₁) (oct_mem_span h₂) (oct_mem_span h₃),
    hv]

private lemma eval_rtg {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : 2 * N < a₂ * b₂ * (b₂ + 1) := by decide)
    (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide) (hv : listCount (intSpan b₁)
      (List.range b₂) (intSpan b₃) sqFast triFast octFast a₁ a₂ a₃ N = v := by decide) :
    rtg a₁ a₂ a₃ (N : ℤ) = v := by
  rw [rtg_def, ← sqFast_eq, ← triFast_eq, ← octFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    List.nodup_range (nodup_intSpan b₃) (sq_mem_span h₁) (tri_mem_range h₂) (oct_mem_span h₃), hv]

private lemma eval_rpg {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : N < a₁ * (b₁ + 1) ^ 2 := by decide) (h₂ : 2 * N < a₂ * (b₂ + 1) * (3 * b₂ + 2) :=
      by decide) (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide)
    (hv : listCount (intSpan b₁) (intSpan b₂) (intSpan b₃) sqFast pentFast octFast
      a₁ a₂ a₃ N = v := by decide) :
    rpg a₁ a₂ a₃ (N : ℤ) = v := by
  rw [rpg_def, ← sqFast_eq, ← pentFast_eq, ← octFast_eq, repCount_eq_listCount (nodup_intSpan b₁)
    (nodup_intSpan b₂) (nodup_intSpan b₃) (sq_mem_span h₁) (pent_mem_span h₂) (oct_mem_span h₃),
    hv]

private lemma eval_tpg {a₁ a₂ a₃ N b₁ b₂ b₃ v : ℕ}
    (h₁ : 2 * N < a₁ * b₁ * (b₁ + 1) := by decide) (h₂ : 2 * N < a₂ * (b₂ + 1) * (3 * b₂ + 2) :=
      by decide) (h₃ : N < a₃ * (b₃ + 1) * (3 * b₃ + 1) := by decide)
    (hv : listCount (List.range b₁) (intSpan b₂) (intSpan b₃) triFast pentFast octFast
      a₁ a₂ a₃ N = v := by decide) :
    tpg a₁ a₂ a₃ (N : ℤ) = v := by
  rw [tpg_def, ← triFast_eq, ← pentFast_eq, ← octFast_eq, repCount_eq_listCount List.nodup_range
    (nodup_intSpan b₂) (nodup_intSpan b₃) (tri_mem_range h₁) (pent_mem_span h₂) (oct_mem_span h₃),
    hv]

/-! ### The 16 Section 5 Counterexamples -/

/-- Counterexample to the printed second equation of Remark 5.3 on line 891 of
`arXiv:2410.13555v1`: at $N = 0$, $rT(1,1,1; 2 \cdot 0) = 1 \ne 4 = 4\,T(1,2,2; 0)$. -/
theorem erratum_athm1_remark_L891 : rT 1 1 1 (2 * (0 : ℕ)) ≠ 4 * T 1 2 2 0 := by
  have h1 : rT 1 1 1 ((0 : ℕ) : ℤ) = 1 := eval_rT (b₁ := 0) (b₂ := 1) (b₃ := 1)
  have h2 : T 1 2 2 ((0 : ℕ) : ℤ) = 1 := eval_T (b₁ := 1) (b₂ := 1) (b₃ := 1)
  change rT 1 1 1 ((0 : ℕ) : ℤ) ≠ 4 * T 1 2 2 ((0 : ℕ) : ℤ)
  rw [h1, h2]; decide

/-- Counterexample to line 1129 of Theorem 5.13 in `arXiv:2410.13555v1`: at $N = 2$,
$Rp(3,3,2; 4 \cdot 2 + 3) = 0 \ne 4 = 4\,tpg(3,2,1; 2)$. -/
theorem erratum_athm11_L1129 : Rp 3 3 2 (4 * (2 : ℕ) + 3) ≠ 4 * tpg 3 2 1 2 := by
  have h1 : Rp 3 3 2 ((11 : ℕ) : ℤ) = 0 := eval_Rp (b₁ := 1) (b₂ := 1) (b₃ := 2)
  have h2 : tpg 3 2 1 ((2 : ℕ) : ℤ) = 1 := eval_tpg (b₁ := 1) (b₂ := 1) (b₃ := 1)
  change Rp 3 3 2 ((11 : ℕ) : ℤ) ≠ 4 * tpg 3 2 1 ((2 : ℕ) : ℤ)
  rw [h1, h2]; decide

/-- Counterexample to line 1130 of Theorem 5.13 in `arXiv:2410.13555v1`: at $N = 1$,
$Rp(3,3,2; 4 \cdot 1 + 1) = 4 \ne 0$. -/
theorem erratum_athm11_L1130 : Rp 3 3 2 (4 * (1 : ℕ) + 1) ≠ 0 := by
  have h1 : Rp 3 3 2 ((5 : ℕ) : ℤ) = 4 := eval_Rp (b₁ := 1) (b₂ := 1) (b₃ := 1)
  change Rp 3 3 2 ((5 : ℕ) : ℤ) ≠ 0
  rw [h1]; decide

/-- Counterexample to line 1179 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 15$,
$T(2,7,7; 60) = 0 \ne 1 = Rt(7,14,4; 15) + Rt(2,7,12; 12)$. -/
theorem erratum_aathm3_L1179 :
    T 2 7 7 (4 * (15 : ℕ)) ≠ Rt 7 14 4 15 + Rt 2 7 12 ((15 : ℤ) - 3) := by
  have h1 : T 2 7 7 ((60 : ℕ) : ℤ) = 0 := eval_T (b₁ := 8) (b₂ := 4) (b₃ := 4)
  have h2 : Rt 7 14 4 ((15 : ℕ) : ℤ) = 0 := eval_Rt (b₁ := 1) (b₂ := 1) (b₃ := 3)
  have h3 : Rt 2 7 12 ((12 : ℕ) : ℤ) = 1 := eval_Rt (b₁ := 2) (b₂ := 1) (b₃ := 2)
  change T 2 7 7 ((60 : ℕ) : ℤ) ≠ Rt 7 14 4 ((15 : ℕ) : ℤ) + Rt 2 7 12 ((12 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1186 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 4$,
$T(2,5,5; 17) = 4 \ne 2 = 2\,tP(10,4,5; 3) + 2\,T(10,12,15; 0)$. -/
theorem erratum_aathm3_L1186 :
    T 2 5 5 (4 * (4 : ℕ) + 1) ≠ 2 * tP 10 4 5 ((4 : ℤ) - 1) + 2 * T 10 12 15 ((4 : ℤ) - 4) := by
  have h1 : T 2 5 5 ((17 : ℕ) : ℤ) = 4 := eval_T (b₁ := 4) (b₂ := 3) (b₃ := 3)
  have h2 : tP 10 4 5 ((3 : ℕ) : ℤ) = 0 := eval_tP (b₁ := 1) (b₂ := 1) (b₃ := 1)
  have h3 : T 10 12 15 ((0 : ℕ) : ℤ) = 1 := eval_T (b₁ := 1) (b₂ := 1) (b₃ := 1)
  change T 2 5 5 ((17 : ℕ) : ℤ) ≠ 2 * tP 10 4 5 ((3 : ℕ) : ℤ) + 2 * T 10 12 15 ((0 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1190 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 3$,
$T(2,5,5; 15) = 2 \ne 0 = 2\,tpg(10,20,1; 2) + 4\,T(3,10,6; -5)$. -/
theorem erratum_aathm3_L1190 :
    T 2 5 5 (4 * (3 : ℕ) + 3) ≠ 2 * tpg 10 20 1 ((3 : ℤ) - 1) + 4 * T 3 10 6 ((3 : ℤ) - 8) := by
  have h1 : T 2 5 5 ((15 : ℕ) : ℤ) = 2 := eval_T (b₁ := 4) (b₂ := 3) (b₃ := 3)
  have h2 : tpg 10 20 1 ((2 : ℕ) : ℤ) = 0 := eval_tpg (b₁ := 1) (b₂ := 0) (b₃ := 1)
  have h3 : T 3 10 6 ((3 : ℤ) - 8) = 0 := by
    rw [T_def]; exact repCount_neg _ _ _ _ _ _ (by decide)
  change T 2 5 5 ((15 : ℕ) : ℤ) ≠ 2 * tpg 10 20 1 ((2 : ℕ) : ℤ) + 4 * T 3 10 6 ((3 : ℤ) - 8)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1191 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 12$,
$T(2,5,5; 251) = 4 \ne 8 = 2\,tpg(10,5,2; 61) + 2\,rT(12,2,3; 12)$. -/
theorem erratum_aathm3_L1191 :
    T 2 5 5 (20 * (12 : ℕ) + 11) ≠ 2 * tpg 10 5 2 (5 * (12 : ℤ) + 1) + 2 * rT 12 2 3 12 := by
  have h1 : T 2 5 5 ((251 : ℕ) : ℤ) = 4 := by
    have hr : List.range 16 = List.range 8 ++ (List.range 8).map (· + 8) := by decide
    have ha : listCount (List.range 8) (List.range 10) (List.range 10)
        triFast triFast triFast 2 5 5 251 = 4 := by decide
    have hb : listCount ((List.range 8).map (· + 8)) (List.range 10) (List.range 10)
        triFast triFast triFast 2 5 5 251 = 0 := by decide
    exact eval_T (b₁ := 16) (b₂ := 10) (b₃ := 10)
      (hv := by rw [hr, listCount_append, ha, hb])
  have h2 : tpg 10 5 2 ((61 : ℕ) : ℤ) = 1 := eval_tpg (b₁ := 4) (b₂ := 3) (b₃ := 3)
  have h3 : rT 12 2 3 ((12 : ℕ) : ℤ) = 3 := eval_rT (b₁ := 1) (b₂ := 4) (b₃ := 3)
  change T 2 5 5 ((251 : ℕ) : ℤ) ≠ 2 * tpg 10 5 2 ((61 : ℕ) : ℤ) + 2 * rT 12 2 3 ((12 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1193 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 5$,
$T(2,5,5; 107) = 8 \ne 4 = 2\,tpg(10,5,2; 25)$. -/
theorem erratum_aathm3_L1193 :
    T 2 5 5 (20 * (5 : ℕ) + 7) ≠ 2 * tpg 10 5 2 (5 * (5 : ℤ)) := by
  have h1 : T 2 5 5 ((107 : ℕ) : ℤ) = 8 := eval_T (b₁ := 10) (b₂ := 7) (b₃ := 7)
  have h2 : tpg 10 5 2 ((25 : ℕ) : ℤ) = 2 := eval_tpg (b₁ := 3) (b₂ := 2) (b₃ := 2)
  change T 2 5 5 ((107 : ℕ) : ℤ) ≠ 2 * tpg 10 5 2 ((25 : ℕ) : ℤ)
  rw [h1, h2]; decide

/-- Counterexample to line 1194 of Theorem 5.15 in `arXiv:2410.13555v1`: at $N = 1$,
$T(2,5,5; 35) = 6 \ne 2 = 2\,tpg(10,5,2; 7)$. -/
theorem erratum_aathm3_L1194 :
    T 2 5 5 (20 * (1 : ℕ) + 15) ≠ 2 * tpg 10 5 2 (5 * (1 : ℤ) + 2) := by
  have h1 : T 2 5 5 ((35 : ℕ) : ℤ) = 6 := eval_T (b₁ := 6) (b₂ := 4) (b₃ := 4)
  have h2 : tpg 10 5 2 ((7 : ℕ) : ℤ) = 1 := eval_tpg (b₁ := 2) (b₂ := 1) (b₃ := 1)
  change T 2 5 5 ((35 : ℕ) : ℤ) ≠ 2 * tpg 10 5 2 ((7 : ℕ) : ℤ)
  rw [h1, h2]; decide

/-- Counterexample to line 1206 of Theorem 5.16 in `arXiv:2410.13555v1`: at $N = 2$,
$rtg(3,12,1; 5) = 1 \ne 3 = tP(6,1,1; 2)$. -/
theorem erratum_thm1203_L1206 : rtg 3 12 1 (2 * (2 : ℕ) + 1) ≠ tP 6 1 1 2 := by
  have h1 : rtg 3 12 1 ((5 : ℕ) : ℤ) = 1 := eval_rtg (b₁ := 1) (b₂ := 1) (b₃ := 1)
  have h2 : tP 6 1 1 ((2 : ℕ) : ℤ) = 3 := eval_tP (b₁ := 1) (b₂ := 1) (b₃ := 1)
  change rtg 3 12 1 ((5 : ℕ) : ℤ) ≠ tP 6 1 1 ((2 : ℕ) : ℤ)
  rw [h1, h2]; decide

/-- Counterexample to line 1215 of Theorem 5.16 in `arXiv:2410.13555v1`: at $N = 0$,
$Tg(3,3,1; 0) = 1 \ne 2 = rtg(3,6,1; 0) + tP(3,2,2; 0)$. -/
theorem erratum_thm1203_L1215 :
    Tg 3 3 1 (2 * (0 : ℕ)) ≠ rtg 3 6 1 (2 * (0 : ℕ)) + tP 3 2 2 0 := by
  have h1 : Tg 3 3 1 ((0 : ℕ) : ℤ) = 1 := eval_Tg (b₁ := 1) (b₂ := 1) (b₃ := 0)
  have h2 : rtg 3 6 1 ((0 : ℕ) : ℤ) = 1 := eval_rtg (b₁ := 0) (b₂ := 1) (b₃ := 0)
  have h3 : tP 3 2 2 ((0 : ℕ) : ℤ) = 1 := eval_tP (b₁ := 1) (b₂ := 0) (b₃ := 0)
  change Tg 3 3 1 ((0 : ℕ) : ℤ) ≠ rtg 3 6 1 ((0 : ℕ) : ℤ) + tP 3 2 2 ((0 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1216 (and duplicated line 1224) of Theorem 5.16 in `arXiv:2410.13555v1`:
at $N = 0$, $Tg(3,3,1; 1) = 1 \ne 2 = rtg(3,6,1; 1) + tG(3,1,1; 0)$. -/
theorem erratum_thm1203_L1216 :
    Tg 3 3 1 (2 * (0 : ℕ) + 1) ≠ rtg 3 6 1 (2 * (0 : ℕ) + 1) + tG 3 1 1 0 := by
  have h1 : Tg 3 3 1 ((1 : ℕ) : ℤ) = 1 := eval_Tg (b₁ := 1) (b₂ := 1) (b₃ := 1)
  have h2 : rtg 3 6 1 ((1 : ℕ) : ℤ) = 1 := eval_rtg (b₁ := 0) (b₂ := 1) (b₃ := 1)
  have h3 : tG 3 1 1 ((0 : ℕ) : ℤ) = 1 := eval_tG (b₁ := 1) (b₂ := 0) (b₃ := 0)
  change Tg 3 3 1 ((1 : ℕ) : ℤ) ≠ rtg 3 6 1 ((1 : ℕ) : ℤ) + tG 3 1 1 ((0 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1223 (and duplicated line 1225) of Theorem 5.17 in
`arXiv:2410.13555v1`: at $N = 0$, $Rt(1,1,2; 0) = 1 \ne 3 = rP(1,1,2; 0) + 2\,rT(1,3,6; 0)$. -/
theorem erratum_aathm71_L1223 : Rt 1 1 2 (2 * (0 : ℕ)) ≠ rP 1 1 2 0 + 2 * rT 1 3 6 0 := by
  have h1 : Rt 1 1 2 ((0 : ℕ) : ℤ) = 1 := eval_Rt (b₁ := 0) (b₂ := 0) (b₃ := 1)
  have h2 : rP 1 1 2 ((0 : ℕ) : ℤ) = 1 := eval_rP (b₁ := 0) (b₂ := 0) (b₃ := 0)
  have h3 : rT 1 3 6 ((0 : ℕ) : ℤ) = 1 := eval_rT (b₁ := 0) (b₂ := 1) (b₃ := 1)
  change Rt 1 1 2 ((0 : ℕ) : ℤ) ≠ rP 1 1 2 ((0 : ℕ) : ℤ) + 2 * rT 1 3 6 ((0 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1270 of Theorem 5.18 in `arXiv:2410.13555v1`: at $N = 7$,
$Rt(3,3,4; 31) = 4 \ne 6 = 2\,T(1,3,3; 7) + 2\,rT(6,3,4; 7) + 2\,rT(2,3,6; 6)$. -/
theorem erratum_aathm18_L1270 :
    Rt 3 3 4 (4 * (7 : ℕ) + 3) ≠
      2 * T 1 3 3 7 + 2 * rT 6 3 4 7 + 2 * rT 2 3 6 ((7 : ℤ) - 1) := by
  have h1 : Rt 3 3 4 ((31 : ℕ) : ℤ) = 4 := eval_Rt (b₁ := 3) (b₂ := 3) (b₃ := 4)
  have h2 : T 1 3 3 ((7 : ℕ) : ℤ) = 1 := eval_T (b₁ := 4) (b₂ := 2) (b₃ := 2)
  have h3 : rT 6 3 4 ((7 : ℕ) : ℤ) = 1 := eval_rT (b₁ := 1) (b₂ := 2) (b₃ := 2)
  have h4 : rT 2 3 6 ((6 : ℕ) : ℤ) = 1 := eval_rT (b₁ := 1) (b₂ := 2) (b₃ := 2)
  change Rt 3 3 4 ((31 : ℕ) : ℤ) ≠
    2 * T 1 3 3 ((7 : ℕ) : ℤ) + 2 * rT 6 3 4 ((7 : ℕ) : ℤ) + 2 * rT 2 3 6 ((6 : ℕ) : ℤ)
  rw [h1, h2, h3, h4]; decide

/-- Counterexample to line 1273 of Theorem 5.18 in `arXiv:2410.13555v1`: at $N = 14$,
$tP(3,1,2; 14) = 6 \ne 8 = rpg(6,4,1; 14) + 2\,rG(12,1,2; 12)$. -/
theorem erratum_aathm18_L1273 :
    tP 3 1 2 14 ≠ rpg 6 4 1 14 + 2 * rG 12 1 2 ((14 : ℤ) - 2) := by
  have h1 : tP 3 1 2 ((14 : ℕ) : ℤ) = 6 := eval_tP (b₁ := 3) (b₂ := 3) (b₃ := 2)
  have h2 : rpg 6 4 1 ((14 : ℕ) : ℤ) = 4 := eval_rpg (b₁ := 1) (b₂ := 1) (b₃ := 2)
  have h3 : rG 12 1 2 ((12 : ℕ) : ℤ) = 2 := eval_rG (b₁ := 1) (b₂ := 2) (b₃ := 1)
  change tP 3 1 2 ((14 : ℕ) : ℤ) ≠ rpg 6 4 1 ((14 : ℕ) : ℤ) + 2 * rG 12 1 2 ((12 : ℕ) : ℤ)
  rw [h1, h2, h3]; decide

/-- Counterexample to line 1279 of Theorem 5.18 in `arXiv:2410.13555v1`: at $N = 0$,
$Rg(2,3,1; 1) = 1 \ne 0 = rG(4,1,4; -1) + tpg(2,2,1; -1) + 2\,tpg(8,8,1; -2)$. -/
theorem erratum_aathm18_L1279 :
    Rg 2 3 1 (2 * (0 : ℕ) + 1) ≠
      rG 4 1 4 ((0 : ℤ) - 1) + tpg 2 2 1 ((0 : ℤ) - 1) + 2 * tpg 8 8 1 ((0 : ℤ) - 2) := by
  have h1 : Rg 2 3 1 ((1 : ℕ) : ℤ) = 1 := eval_Rg (b₁ := 0) (b₂ := 0) (b₃ := 1)
  have h2 : rG 4 1 4 ((0 : ℤ) - 1) = 0 := by
    rw [rG_def]; exact repCount_neg _ _ _ _ _ _ (by decide)
  have h3 : tpg 2 2 1 ((0 : ℤ) - 1) = 0 := by
    rw [tpg_def]; exact repCount_neg _ _ _ _ _ _ (by decide)
  have h4 : tpg 8 8 1 ((0 : ℤ) - 2) = 0 := by
    rw [tpg_def]; exact repCount_neg _ _ _ _ _ _ (by decide)
  change Rg 2 3 1 ((1 : ℕ) : ℤ) ≠
    rG 4 1 4 ((0 : ℤ) - 1) + tpg 2 2 1 ((0 : ℤ) - 1) + 2 * tpg 8 8 1 ((0 : ℤ) - 2)
  rw [h1, h2, h3, h4]; decide

end Papers.arxiv_2410_13555
