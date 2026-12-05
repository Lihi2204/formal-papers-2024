module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Exponential bounds for
   monochromatic sums equal to products", arXiv:2408.11591, https://arxiv.org/abs/2408.11591.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers

import PaperLib.Combinatorics.Ramsey.HypergraphBounds

/-!
# Definitions, Clique Ramsey Bounds, and Configuration Thresholds for `arXiv:2408.11591`

This module establishes the foundational definitions, interval-product algebra, multicolor clique
Ramsey estimates, and monochromatic sum-equals-product Ramsey predicates for Matt Bowen's paper
*Exponential bounds for monochromatic sums equal to products* (`arXiv:2408.11591v1`).

1. **Symmetric multicolor clique Ramsey numbers**: `cliqueRamseySymm k r` specializes
   `SimpleGraph.multicolorCliqueRamsey` to `r` copies of `K_k`, provides an ordered-pair coloring
   extraction lemma (`exists_monochromatic_strictMono_of_cliqueRamseySymm_le`), proves the
   Chung--Grinstead upper bound `cliqueRamseySymm 3 r ≤ r ^ r` for `3 ≤ r` together with the
   `r = 2` counterexample `cliqueRamseySymm 3 2 = 6 > 2 ^ 2`, and records the uniform multinomial
   bound `cliqueRamseySymm 3 r ≤ r ^ (2 * r)` for all `2 ≤ r`.
2. **Interval subproducts**: `subprod s i j` formalizes $s_{i,j} = \prod_{k = i}^{j - 1} s_k$ with
   $s_{i,i} = 1$, concatenation $s_{i,k} \cdot s_{k,j} = s_{i,j}$, and lower/upper growth bounds.
3. **Monochromatic sum-equals-product and multiplicative Schur predicates**:
   - `generalSumEqProdSet` and `HasMonoGeneralSumEqProd` for $\{a_i, \sum_i a_i, x_j, \prod_j x_j\}$
     with $\sum_{i=1}^n a_i = \prod_{j=1}^m x_j$;
   - `sumEqProdSet`, `HasMonoSumEqProd`, `IsSumEqProdRamsey`, and `sumEqProdRamsey` for $H(r)$ with
     non-unit multiplicative factors $x, y \ge 2$ (matching $S_\times(r)$ on $\{2, \dots, N\}$),
     paired with `HasMonoSumEqProdUnrestricted`, `IsSumEqProdUnrestrictedRamsey`, and
     `sumEqProdUnrestrictedRamsey` for the literal $x, y \ge 1$ wording;
   - `IsMulSchurRamsey` and `mulSchurNumber` for the multiplicative Schur number $S_\times(r)$ on
     $\{2, \dots, N\}$, complementing `Nat.schurNumber` ($S_+(r)$).

## Main declarations

- `Papers.arxiv_2408_11591.cliqueRamseySymm`,
  `Papers.arxiv_2408_11591.exists_monochromatic_strictMono_of_cliqueRamseySymm_le`,
  `Papers.arxiv_2408_11591.cliqueRamseySymm_three_le_self_pow`,
  `Papers.arxiv_2408_11591.not_cliqueRamseySymm_three_two_le_two_pow_two`,
  `Papers.arxiv_2408_11591.cliqueRamseySymm_three_le_pow_two_mul`.
- `Papers.arxiv_2408_11591.subprod`, `Papers.arxiv_2408_11591.subprod_mul_subprod`.
- `Papers.arxiv_2408_11591.generalSumEqProdSet`,
  `Papers.arxiv_2408_11591.HasMonoGeneralSumEqProd`.
- `Papers.arxiv_2408_11591.sumEqProdSet`, `Papers.arxiv_2408_11591.HasMonoSumEqProd`,
  `Papers.arxiv_2408_11591.IsSumEqProdRamsey`, `Papers.arxiv_2408_11591.sumEqProdRamsey`,
  `Papers.arxiv_2408_11591.HasMonoSumEqProdUnrestricted`,
  `Papers.arxiv_2408_11591.IsSumEqProdUnrestrictedRamsey`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey`.
- `Papers.arxiv_2408_11591.IsMulSchurRamsey`, `Papers.arxiv_2408_11591.mulSchurNumber`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.11591v1`):
- `main.tex:108–115` (`\label{thm: m}`): `sumEqProdRamsey`, `sumEqProdUnrestrictedRamsey`,
  `HasMonoGeneralSumEqProd`.
- `main.tex:129`: `cliqueRamseySymm`, `subprod`.
- `main.tex:145`: `cliqueRamseySymm_three_le_self_pow`,
  `not_cliqueRamseySymm_three_two_le_two_pow_two`.
- `main.tex:156`: `IsMulSchurRamsey`, `mulSchurNumber` (paired with `Nat.schurNumber`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2408_11591

/-! ### 1. Symmetric Multicolor Clique Ramsey Numbers $R(k; r)$ -/

/-- The symmetric `r`-color clique Ramsey number $R(k; r)$, defined on the canonical shared carrier
`SimpleGraph.multicolorCliqueRamsey` for `r` copies of the complete graph $K_k$. -/
noncomputable def cliqueRamseySymm (k r : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)

/-- Definitional unfolding of `cliqueRamseySymm` to `SimpleGraph.multicolorCliqueRamsey`. -/
lemma cliqueRamseySymm_def (k r : ℕ) :
    cliqueRamseySymm k r = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) := by rfl

@[simp, grind =]
theorem cliqueRamseySymm_le_iff {k r N : ℕ} :
    cliqueRamseySymm k r ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [cliqueRamseySymm_def, SimpleGraph.multicolorCliqueRamsey_le_iff]

theorem lt_cliqueRamseySymm_iff {k r N : ℕ} :
    N < cliqueRamseySymm k r ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [← not_le, cliqueRamseySymm_le_iff]

@[simp, grind =]
theorem cliqueRamseySymm_zero_right (k : ℕ) : cliqueRamseySymm k 0 = 2 := by
  rw [cliqueRamseySymm_def, SimpleGraph.multicolorCliqueRamsey_isEmpty]

@[simp, grind =]
theorem cliqueRamseySymm_one_right (k : ℕ) : cliqueRamseySymm k 1 = k := by
  rw [cliqueRamseySymm_def, SimpleGraph.multicolorCliqueRamsey_unique]

/-- Left zero boundary value: `cliqueRamseySymm 0 r = 0` for `1 ≤ r`. -/
theorem cliqueRamseySymm_zero_left {r : ℕ} (hr : 1 ≤ r) : cliqueRamseySymm 0 r = 0 := by
  rw [cliqueRamseySymm_def]
  exact SimpleGraph.multicolorCliqueRamsey_eq_zero_of_exists_eq_zero ⟨⟨0, hr⟩, rfl⟩

/-- Left unit boundary value: `cliqueRamseySymm 1 r = 1` for `1 ≤ r`. -/
theorem cliqueRamseySymm_one_left {r : ℕ} (hr : 1 ≤ r) : cliqueRamseySymm 1 r = 1 := by
  rw [cliqueRamseySymm_def]
  exact SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl)
    ⟨⟨0, hr⟩, rfl⟩

/-- Monotonicity of `cliqueRamseySymm k r` in the clique order `k`. -/
theorem cliqueRamseySymm_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : ℕ) :
    cliqueRamseySymm k₁ r ≤ cliqueRamseySymm k₂ r := by
  rw [cliqueRamseySymm_def, cliqueRamseySymm_def]
  exact SimpleGraph.multicolorCliqueRamsey_mono fun _ ↦ hk

/-- Monotonicity of `cliqueRamseySymm k r` in the positive number of colors `r`. -/
theorem cliqueRamseySymm_mono_right (k : ℕ) {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hrr : r₁ ≤ r₂) :
    cliqueRamseySymm k r₁ ≤ cliqueRamseySymm k r₂ := by
  have hr₂ : 1 ≤ r₂ := le_trans hr₁ hrr
  rcases k with _ | _ | k
  · rw [cliqueRamseySymm_zero_left hr₁, cliqueRamseySymm_zero_left hr₂]
  · rw [cliqueRamseySymm_one_left hr₁, cliqueRamseySymm_one_left hr₂]
  · rw [cliqueRamseySymm_le_iff, SimpleGraph.isEdgeRamsey_iff]
    intro C
    let emb : Fin r₁ → Fin r₂ := fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hrr⟩
    have hemb : Function.Injective emb := fun i j hij ↦
      Fin.ext (by simpa [emb] using congrArg Fin.val hij)
    have hR := SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r₂ ↦ k + 2)
    rw [← cliqueRamseySymm_def] at hR
    obtain ⟨j, hj⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR (C.compRight emb)
    obtain ⟨f⟩ := hj
    have h01 : (⊤ : SimpleGraph (Fin (k + 2))).Adj 0 1 := by simp
    have hadj : ((C.compRight emb).labelGraph j).Adj (f 0) (f 1) := f.toHom.map_adj h01
    obtain ⟨hne, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp hadj
    change emb (C.get (f 0) (f 1) hne) = j at hget
    refine ⟨C.get (f 0) (f 1) hne, ?_⟩
    rw [← SimpleGraph.EdgeLabeling.labelGraph_compRight_of_injective C hemb, hget]
    exact ⟨f⟩

/-- Lower bound `k ≤ cliqueRamseySymm k r` whenever `1 ≤ r`. -/
theorem le_cliqueRamseySymm (k : ℕ) {r : ℕ} (hr : 1 ≤ r) : k ≤ cliqueRamseySymm k r := by
  calc k = cliqueRamseySymm k 1 := (cliqueRamseySymm_one_right k).symm
    _ ≤ cliqueRamseySymm k r := cliqueRamseySymm_mono_right k le_rfl hr

/-- Ordered-pair Ramsey principle matching `main.tex:129`: for any `M ≥ R(k; r)` and any
`r`-coloring `c` of pairs `1 ≤ i < j ≤ M`, there exist a color `col : Fin r` and a strictly
increasing sequence `idx : Fin k → ℕ` in `{1, ..., M}` whose pairs `(idx g, idx h)` (`g < h`) all
have color `col`. -/
theorem exists_monochromatic_strictMono_of_cliqueRamseySymm_le {k r M : ℕ}
    (hM : cliqueRamseySymm k r ≤ M) (c : ℕ → ℕ → Fin r) :
    ∃ (col : Fin r) (idx : Fin k → ℕ),
      StrictMono idx ∧ (∀ g : Fin k, 1 ≤ idx g ∧ idx g ≤ M) ∧
        ∀ g h : Fin k, g < h → c (idx g) (idx h) = col := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Fin.elim0 (c 0 0)
  · let sym : Fin M → Fin M → Fin r := fun a b ↦
      c (min a.val b.val + 1) (max a.val b.val + 1)
    have hsym : ∀ a b : Fin M, sym a b = sym b a := fun a b ↦ by
      dsimp [sym]; rw [Nat.min_comm, Nat.max_comm]
    let C : SimpleGraph.TopEdgeLabeling (Fin M) (Fin r) :=
      SimpleGraph.EdgeLabeling.mk (fun a b _ ↦ sym a b) (fun a b _ ↦ hsym b a)
    obtain ⟨col, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp (cliqueRamseySymm_le_iff.mp hM) C
    let s : Finset (Fin M) := Finset.univ.image f
    have hs_card : s.card = k := by
      dsimp [s]
      rw [Finset.card_image_of_injective Finset.univ (show Function.Injective ⇑f from f.injective),
        Finset.card_univ, Fintype.card_fin]
    let emb : Fin k ↪o Fin M := s.orderEmbOfFin hs_card
    refine ⟨col, fun g ↦ (emb g).val + 1, ?_, ?_, ?_⟩
    · intro g h hgh
      have hlt : (emb g).val < (emb h).val := emb.strictMono hgh
      dsimp only
      omega
    · intro g
      have hlt : (emb g).val < M := (emb g).isLt
      dsimp only
      omega
    · intro g h hgh
      have hg_mem : emb g ∈ s := s.orderEmbOfFin_mem hs_card g
      have hh_mem : emb h ∈ s := s.orderEmbOfFin_mem hs_card h
      obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hg_mem
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hh_mem
      have hlt_val : (emb g).val < (emb h).val := emb.strictMono hgh
      have huv : u ≠ v := by
        intro heq; subst heq; rw [hu] at hv; exact (ne_of_lt hlt_val) (congrArg Fin.val hv)
      have hadj : (C.labelGraph col).Adj (emb g) (emb h) := by
        rw [← hu, ← hv]; exact f.toHom.map_adj huv
      have hget : sym (emb g) (emb h) = col := by
        simpa only [C, SimpleGraph.EdgeLabeling.get_mk] using
          ((SimpleGraph.TopEdgeLabeling.labelGraph_adj (emb g) (emb h)).mp hadj).2
      dsimp [sym] at hget
      rw [Nat.min_eq_left (le_of_lt hlt_val), Nat.max_eq_right (le_of_lt hlt_val)] at hget
      exact hget

/-- Exact value $R(3; 2) = 6$. -/
@[simp, grind =]
theorem cliqueRamseySymm_three_two : cliqueRamseySymm 3 2 = 6 := by
  rw [cliqueRamseySymm_def, SimpleGraph.multicolorCliqueRamsey_fin_two,
    SimpleGraph.cliqueRamsey_three_three]

/-- Counterexample at $r = 2$ to the inequality $R(3; r) \le r^r$ cited in `main.tex:145`:
$R(3; 2) = 6 > 4 = 2^2$. -/
theorem not_cliqueRamseySymm_three_two_le_two_pow_two :
    ¬ cliqueRamseySymm 3 2 ≤ 2 ^ 2 := by
  rw [cliqueRamseySymm_three_two]
  decide

private lemma multicolorCliqueRamsey_update_three_two_le {r : ℕ} (i : Fin (r + 1)) :
    SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (r + 1) ↦ 3) i 2) ≤
      cliqueRamseySymm 3 r := by
  classical
  rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
  intro C
  by_cases hex : ∃ e : (⊤ : SimpleGraph (Fin (cliqueRamseySymm 3 r))).edgeSet, C e = i
  · obtain ⟨⟨e, he⟩, hCe⟩ := hex
    induction e using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := he
      have hadj : (C.labelGraph i).Adj u v :=
        (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr ⟨huv, hCe⟩
      refine ⟨i, ?_⟩
      rw [Function.update_self]
      refine ⟨⟨⟨fun x ↦ if x = 0 then u else v, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
      · fin_cases x <;> fin_cases y
        · exact (hxy rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hxy rfl).elim
      · fin_cases x <;> fin_cases y
        · rfl
        · exact (huv hxy).elim
        · exact (huv hxy.symm).elim
        · rfl
  · push Not at hex
    let C₀ : SimpleGraph.TopEdgeLabeling (Fin (cliqueRamseySymm 3 r)) (Fin r) := fun e ↦
      if hlt : (C e).val < i.val then
        ⟨(C e).val, by have := i.isLt; omega⟩
      else
        ⟨(C e).val - 1, by
          have := (C e).isLt
          have hval_ne : (C e).val ≠ i.val := fun hv ↦ hex e (Fin.ext hv)
          omega⟩
    have hC_eq : C₀.compRight i.succAbove = C := by
      funext e
      apply Fin.ext
      have hval_ne : (C e).val ≠ i.val := fun hv ↦ hex e (Fin.ext hv)
      change (i.succAbove (C₀ e)).val = (C e).val
      dsimp [C₀, Fin.succAbove]
      split_ifs with h1 h2 h2
      · simp only [Fin.val_castSucc]
      · simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
      · simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
      · simp only [Fin.val_succ]; omega
    have hR := SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin r ↦ 3)
    rw [← cliqueRamseySymm_def] at hR
    obtain ⟨j, hj⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR C₀
    refine ⟨i.succAbove j, ?_⟩
    rw [Function.update_of_ne (Fin.succAbove_ne i j), ← hC_eq,
      SimpleGraph.EdgeLabeling.labelGraph_compRight_of_injective C₀ Fin.succAbove_right_injective]
    exact hj

/-- Standard multicolor triangle Ramsey recurrence:
$R(3; r + 1) \le (r + 1)(R(3; r) - 1) + 2$ for every $r \ge 1$. -/
theorem cliqueRamseySymm_three_succ_le {r : ℕ} (hr : 1 ≤ r) :
    cliqueRamseySymm 3 (r + 1) ≤ (r + 1) * (cliqueRamseySymm 3 r - 1) + 2 := by
  classical
  have hrec := SimpleGraph.multicolorCliqueRamsey_add_card_le
    (κ := Fin (r + 1)) (k := fun _ ↦ 3) (fun _ ↦ by decide)
  rw [← cliqueRamseySymm_def, Fintype.card_fin] at hrec
  change cliqueRamseySymm 3 (r + 1) + (r + 1) ≤
    2 + ∑ i : Fin (r + 1),
      SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (r + 1) ↦ 3) i 2) at hrec
  have hsum : ∑ i : Fin (r + 1),
      SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (r + 1) ↦ 3) i 2) ≤
      (r + 1) * cliqueRamseySymm 3 r := by
    calc ∑ i : Fin (r + 1),
          SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (r + 1) ↦ 3) i 2)
        ≤ ∑ _i : Fin (r + 1), cliqueRamseySymm 3 r :=
          Finset.sum_le_sum fun i _ ↦ multicolorCliqueRamsey_update_three_two_le i
      _ = (r + 1) * cliqueRamseySymm 3 r := by simp
  have hge3 : 3 ≤ cliqueRamseySymm 3 r := le_cliqueRamseySymm 3 hr
  have hmul : (r + 1) * (cliqueRamseySymm 3 r - 1) + (r + 1) = (r + 1) * cliqueRamseySymm 3 r := by
    have : cliqueRamseySymm 3 r - 1 + 1 = cliqueRamseySymm 3 r := by omega
    calc (r + 1) * (cliqueRamseySymm 3 r - 1) + (r + 1)
        = (r + 1) * (cliqueRamseySymm 3 r - 1 + 1) := (Nat.mul_succ _ _).symm
      _ = (r + 1) * cliqueRamseySymm 3 r := by rw [this]
  omega

/-- Chung--Grinstead upper bound (`main.tex:145`): $R(3; r) \le r^r$ for every $r \ge 3$. -/
theorem cliqueRamseySymm_three_le_self_pow {r : ℕ} (hr : 3 ≤ r) :
    cliqueRamseySymm 3 r ≤ r ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have h2 : cliqueRamseySymm 3 3 ≤ 3 * (cliqueRamseySymm 3 2 - 1) + 2 :=
      cliqueRamseySymm_three_succ_le (by decide)
    rw [cliqueRamseySymm_three_two] at h2
    omega
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : cliqueRamseySymm 3 (3 + d + 1) ≤
        (3 + d + 1) * (cliqueRamseySymm 3 (3 + d) - 1) + 2 :=
      cliqueRamseySymm_three_succ_le (by omega)
    have hge : 1 ≤ cliqueRamseySymm 3 (3 + d) :=
      le_trans (by decide) (le_cliqueRamseySymm 3 (by omega))
    have hmul1 : (3 + d + 1) * (cliqueRamseySymm 3 (3 + d) - 1) + (3 + d + 1) =
        (3 + d + 1) * cliqueRamseySymm 3 (3 + d) := by
      have : cliqueRamseySymm 3 (3 + d) - 1 + 1 = cliqueRamseySymm 3 (3 + d) := by omega
      calc (3 + d + 1) * (cliqueRamseySymm 3 (3 + d) - 1) + (3 + d + 1)
          = (3 + d + 1) * (cliqueRamseySymm 3 (3 + d) - 1 + 1) := (Nat.mul_succ _ _).symm
        _ = (3 + d + 1) * cliqueRamseySymm 3 (3 + d) := by rw [this]
    have hmul2 : (3 + d + 1) * cliqueRamseySymm 3 (3 + d) ≤ (3 + d + 1) * (3 + d) ^ (3 + d) :=
      Nat.mul_le_mul_left _ (ih (by omega))
    have hpow : (3 + d + 1) * (3 + d) ^ (3 + d) ≤ (3 + d + 1) ^ (3 + d + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega

/-- Uniform multinomial upper bound $R(3; r) \le r^{2 r}$ valid for all $r \ge 2$ (including
$r = 2$). -/
theorem cliqueRamseySymm_three_le_pow_two_mul {r : ℕ} (hr : 2 ≤ r) :
    cliqueRamseySymm 3 r ≤ r ^ (2 * r) := by
  have hnt : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  calc cliqueRamseySymm 3 r
      ≤ Nat.multinomial Finset.univ (fun _ : Fin r ↦ 3 - 1) :=
        SimpleGraph.multicolorCliqueRamsey_le_multinomial (fun _ ↦ by decide)
    _ ≤ (Finset.univ : Finset (Fin r)).card ^ (∑ _i : Fin r, (3 - 1)) :=
        Nat.multinomial_le_card_pow Finset.univ (fun _ : Fin r ↦ 3 - 1)
    _ = r ^ (2 * r) := by
        simp [Nat.mul_comm]

/-! ### 2. Interval Subproducts $s_{i, j}$ -/

/-- Interval subproduct $s_{i, j} = \prod_{k = i}^{j - 1} s_k$ (`main.tex:129`), equal to `1` when
`j ≤ i`. -/
def subprod (s : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∏ k ∈ Finset.Ico i j, s k

/-- Definitional unfolding of `subprod`. -/
lemma subprod_def (s : ℕ → ℕ) (i j : ℕ) :
    subprod s i j = ∏ k ∈ Finset.Ico i j, s k := by rfl

@[simp, grind =]
theorem subprod_self (s : ℕ → ℕ) (i : ℕ) : subprod s i i = 1 := by
  simp [subprod_def]

theorem subprod_of_ge (s : ℕ → ℕ) {i j : ℕ} (hij : j ≤ i) : subprod s i j = 1 := by
  rw [subprod_def, Finset.Ico_eq_empty (by omega), Finset.prod_empty]

@[simp, grind =]
theorem subprod_succ_right (s : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    subprod s i (j + 1) = subprod s i j * s j := by
  rw [subprod_def, subprod_def, Finset.prod_Ico_succ_top hij]

/-- Single-step interval subproduct $s_{i, i + 1} = s_i$. -/
theorem subprod_succ_self (s : ℕ → ℕ) (i : ℕ) : subprod s i (i + 1) = s i := by
  rw [subprod_succ_right s le_rfl, subprod_self, one_mul]

/-- Multiplicative concatenation $s_{i, k} \cdot s_{k, j} = s_{i, j}$ for $i \le k \le j$. -/
theorem subprod_mul_subprod (s : ℕ → ℕ) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    subprod s i k * subprod s k j = subprod s i j := by
  rw [subprod_def, subprod_def, subprod_def, Finset.prod_Ico_consecutive s hik hkj]

/-- Positivity `1 ≤ subprod s i j` when every factor on `[i, j)` is positive. -/
theorem subprod_pos {s : ℕ → ℕ} {i j : ℕ} (hs : ∀ k ∈ Finset.Ico i j, 1 ≤ s k) :
    1 ≤ subprod s i j := by
  rw [subprod_def]
  exact Finset.one_le_prod hs

/-- Lower bound `K ≤ subprod s i j` when `i < j`, `1 ≤ K`, and every factor on `[i, j)` is at
least `K`. -/
theorem le_subprod_of_lt {s : ℕ → ℕ} {i j K : ℕ} (hij : i < j) (hK : 1 ≤ K)
    (hs : ∀ k ∈ Finset.Ico i j, K ≤ s k) : K ≤ subprod s i j := by
  have hj : j = (j - 1) + 1 := by omega
  rw [hj, subprod_succ_right s (by omega)]
  have h1 : 1 ≤ subprod s i (j - 1) :=
    subprod_pos fun k hk ↦ le_trans hK (hs k (Finset.Ico_subset_Ico_right (by omega) hk))
  have h2 : K ≤ s (j - 1) := hs (j - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  calc K = 1 * K := (one_mul K).symm
    _ ≤ subprod s i (j - 1) * s (j - 1) := Nat.mul_le_mul h1 h2

/-- Upper bound `subprod s i j ≤ B ^ (j - i)` when every factor on `[i, j)` is at most `B`. -/
theorem subprod_le_pow {s : ℕ → ℕ} {i j B : ℕ} (hs : ∀ k ∈ Finset.Ico i j, s k ≤ B) :
    subprod s i j ≤ B ^ (j - i) := by
  rw [subprod_def]
  calc ∏ k ∈ Finset.Ico i j, s k
      ≤ ∏ _k ∈ Finset.Ico i j, B := Finset.prod_le_prod hs
    _ = B ^ (j - i) := by simp

/-! ### 3. Monochromatic Sum-Equals-Product and Multiplicative Schur Configurations -/

/-- The finite configuration set $\{a_i, \sum_i a_i, x_j, \prod_j x_j\}$ for an `n`-tuple `a` and
an `m`-tuple `x` (`main.tex:113`). -/
def generalSumEqProdSet {m n : ℕ} (a : Fin n → ℕ) (x : Fin m → ℕ) : Finset ℕ :=
  Finset.univ.image a ∪ {∑ i, a i} ∪ Finset.univ.image x ∪ {∏ j, x j}

/-- Definitional unfolding of `generalSumEqProdSet`. -/
lemma generalSumEqProdSet_def {m n : ℕ} (a : Fin n → ℕ) (x : Fin m → ℕ) :
    generalSumEqProdSet a x =
      Finset.univ.image a ∪ {∑ i, a i} ∪ Finset.univ.image x ∪ {∏ j, x j} := by rfl

@[simp, grind =]
theorem mem_generalSumEqProdSet_iff {m n : ℕ} {a : Fin n → ℕ} {x : Fin m → ℕ} {z : ℕ} :
    z ∈ generalSumEqProdSet a x ↔
      (∃ i, a i = z) ∨ z = ∑ i, a i ∨ (∃ j, x j = z) ∨ z = ∏ j, x j := by
  simp only [generalSumEqProdSet_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_singleton]
  tauto

/-- A coloring `c : Finset.Icc 1 N → κ` admits a monochromatic general `(m, n)` sum-equals-product
configuration (`main.tex:113`) if there exist `a : Fin n → ℕ`, `x : Fin m → ℕ`, and `col : κ` with
`∑ i, a i = ∏ j, x j` such that `generalSumEqProdSet a x ⊆ {1, ..., N}` is monochromatic in color
`col`. -/
def HasMonoGeneralSumEqProd {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) (m n : ℕ) : Prop :=
  ∃ (col : κ) (a : Fin n → ℕ) (x : Fin m → ℕ),
    ∑ i, a i = ∏ j, x j ∧
      ∃ hsub : generalSumEqProdSet a x ⊆ Finset.Icc 1 N,
        ∀ z (hz : z ∈ generalSumEqProdSet a x), c ⟨z, hsub hz⟩ = col

/-- Definitional unfolding of `HasMonoGeneralSumEqProd`. -/
lemma hasMonoGeneralSumEqProd_def {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) (m n : ℕ) :
    HasMonoGeneralSumEqProd N c m n =
      ∃ (col : κ) (a : Fin n → ℕ) (x : Fin m → ℕ),
        ∑ i, a i = ∏ j, x j ∧
          ∃ hsub : generalSumEqProdSet a x ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ generalSumEqProdSet a x), c ⟨z, hsub hz⟩ = col := by rfl

@[simp, grind =]
theorem hasMonoGeneralSumEqProd_iff {κ : Type*} {N : ℕ} {c : Finset.Icc 1 N → κ} {m n : ℕ} :
    HasMonoGeneralSumEqProd N c m n ↔
      ∃ (col : κ) (a : Fin n → ℕ) (x : Fin m → ℕ),
        ∑ i, a i = ∏ j, x j ∧
          ∃ hsub : generalSumEqProdSet a x ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ generalSumEqProdSet a x), c ⟨z, hsub hz⟩ = col := by rfl

/-- The six-term configuration set $\{a, b, a + b, x, y, x \cdot y\}$ (`main.tex:109`). -/
def sumEqProdSet (a b x y : ℕ) : Finset ℕ :=
  {a, b, a + b, x, y, x * y}

/-- Definitional unfolding of `sumEqProdSet`. -/
lemma sumEqProdSet_def (a b x y : ℕ) :
    sumEqProdSet a b x y = {a, b, a + b, x, y, x * y} := by rfl

@[simp, grind =]
theorem mem_sumEqProdSet_iff {a b x y z : ℕ} :
    z ∈ sumEqProdSet a b x y ↔
      z = a ∨ z = b ∨ z = a + b ∨ z = x ∨ z = y ∨ z = x * y := by
  simp [sumEqProdSet_def]

/-- A coloring `c : Finset.Icc 1 N → κ` admits a non-degenerate monochromatic sum-equals-product
configuration (`2 ≤ x`, `2 ≤ y`, matching $S_\times(r)$ on $\{2, \dots, N\}$) if some
`sumEqProdSet a b x y ⊆ {1, ..., N}` with `a + b = x * y` and `2 ≤ x, y` is monochromatic. -/
def HasMonoSumEqProd {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) : Prop :=
  ∃ (col : κ) (a b x y : ℕ),
    2 ≤ x ∧ 2 ≤ y ∧ a + b = x * y ∧
      ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
        ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col

/-- Definitional unfolding of `HasMonoSumEqProd`. -/
lemma hasMonoSumEqProd_def {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) :
    HasMonoSumEqProd N c =
      ∃ (col : κ) (a b x y : ℕ),
        2 ≤ x ∧ 2 ≤ y ∧ a + b = x * y ∧
          ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col := by rfl

@[simp, grind =]
theorem hasMonoSumEqProd_iff {κ : Type*} {N : ℕ} {c : Finset.Icc 1 N → κ} :
    HasMonoSumEqProd N c ↔
      ∃ (col : κ) (a b x y : ℕ),
        2 ≤ x ∧ 2 ≤ y ∧ a + b = x * y ∧
          ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col := by rfl

/-- Threshold predicate `IsSumEqProdRamsey N r`: every `r`-coloring of `{1, ..., N}` contains a
monochromatic `{a, b, a + b, x, y, x * y}` with `a + b = x * y` and non-unit factors `2 ≤ x, y`. -/
def IsSumEqProdRamsey (N r : ℕ) : Prop :=
  ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProd N c

/-- Definitional unfolding of `IsSumEqProdRamsey`. -/
lemma isSumEqProdRamsey_def (N r : ℕ) :
    IsSumEqProdRamsey N r = ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProd N c := by rfl

@[simp, grind =]
theorem isSumEqProdRamsey_iff {N r : ℕ} :
    IsSumEqProdRamsey N r ↔ ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProd N c := by rfl

/-- Monotonicity of `IsSumEqProdRamsey` in the interval upper bound `N`. -/
theorem IsSumEqProdRamsey.mono {M N r : ℕ} (hM : IsSumEqProdRamsey M r) (hMN : M ≤ N) :
    IsSumEqProdRamsey N r := by
  intro c
  let cM : Finset.Icc 1 M → Fin r := fun u ↦ c ⟨u.1, Finset.Icc_subset_Icc_right hMN u.2⟩
  obtain ⟨col, a, b, x, y, hx, hy, heq, hsub, hcol⟩ := hM cM
  exact ⟨col, a, b, x, y, hx, hy, heq,
    fun z hz ↦ Finset.Icc_subset_Icc_right hMN (hsub hz), fun z hz ↦ hcol z hz⟩

/-- The Ramsey number $H(r)$ (`main.tex:109`) for monochromatic `{a, b, a + b, x, y, x * y}` with
`a + b = x * y` and non-unit multiplicative factors `2 ≤ x, y`. -/
noncomputable def sumEqProdRamsey (r : ℕ) : ℕ :=
  sInf {N : ℕ | IsSumEqProdRamsey N r}

/-- Definitional unfolding of `sumEqProdRamsey`. -/
lemma sumEqProdRamsey_def (r : ℕ) :
    sumEqProdRamsey r = sInf {N : ℕ | IsSumEqProdRamsey N r} := by rfl

/-- Unrestricted monochromatic sum-equals-product configuration predicate allowing `x = 1` or
`y = 1` (`1 ≤ a, b, x, y`). -/
def HasMonoSumEqProdUnrestricted {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) : Prop :=
  ∃ (col : κ) (a b x y : ℕ),
    a + b = x * y ∧
      ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
        ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col

/-- Definitional unfolding of `HasMonoSumEqProdUnrestricted`. -/
lemma hasMonoSumEqProdUnrestricted_def {κ : Type*} (N : ℕ) (c : Finset.Icc 1 N → κ) :
    HasMonoSumEqProdUnrestricted N c =
      ∃ (col : κ) (a b x y : ℕ),
        a + b = x * y ∧
          ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col := by rfl

@[simp, grind =]
theorem hasMonoSumEqProdUnrestricted_iff {κ : Type*} {N : ℕ} {c : Finset.Icc 1 N → κ} :
    HasMonoSumEqProdUnrestricted N c ↔
      ∃ (col : κ) (a b x y : ℕ),
        a + b = x * y ∧
          ∃ hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N,
            ∀ z (hz : z ∈ sumEqProdSet a b x y), c ⟨z, hsub hz⟩ = col := by rfl

/-- Every non-unit witness (`2 ≤ x, y`) is in particular an unrestricted witness (`1 ≤ x, y`). -/
theorem HasMonoSumEqProd.to_unrestricted {κ : Type*} {N : ℕ} {c : Finset.Icc 1 N → κ}
    (h : HasMonoSumEqProd N c) : HasMonoSumEqProdUnrestricted N c := by
  obtain ⟨col, a, b, x, y, -, -, heq, hsub, hcol⟩ := h
  exact ⟨col, a, b, x, y, heq, hsub, hcol⟩

/-- Threshold predicate `IsSumEqProdUnrestrictedRamsey N r` for the literal wording allowing
`x = 1` or `y = 1`. -/
def IsSumEqProdUnrestrictedRamsey (N r : ℕ) : Prop :=
  ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProdUnrestricted N c

/-- Definitional unfolding of `IsSumEqProdUnrestrictedRamsey`. -/
lemma isSumEqProdUnrestrictedRamsey_def (N r : ℕ) :
    IsSumEqProdUnrestrictedRamsey N r =
      ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProdUnrestricted N c := by rfl

@[simp, grind =]
theorem isSumEqProdUnrestrictedRamsey_iff {N r : ℕ} :
    IsSumEqProdUnrestrictedRamsey N r ↔
      ∀ c : Finset.Icc 1 N → Fin r, HasMonoSumEqProdUnrestricted N c := by rfl

/-- `IsSumEqProdRamsey N r` implies `IsSumEqProdUnrestrictedRamsey N r`. -/
theorem IsSumEqProdRamsey.to_unrestricted {N r : ℕ} (h : IsSumEqProdRamsey N r) :
    IsSumEqProdUnrestrictedRamsey N r :=
  fun c ↦ (h c).to_unrestricted

/-- Monotonicity of `IsSumEqProdUnrestrictedRamsey` in `N`. -/
theorem IsSumEqProdUnrestrictedRamsey.mono {M N r : ℕ}
    (hM : IsSumEqProdUnrestrictedRamsey M r) (hMN : M ≤ N) :
    IsSumEqProdUnrestrictedRamsey N r := by
  intro c
  let cM : Finset.Icc 1 M → Fin r := fun u ↦ c ⟨u.1, Finset.Icc_subset_Icc_right hMN u.2⟩
  obtain ⟨col, a, b, x, y, heq, hsub, hcol⟩ := hM cM
  exact ⟨col, a, b, x, y, heq,
    fun z hz ↦ Finset.Icc_subset_Icc_right hMN (hsub hz), fun z hz ↦ hcol z hz⟩

/-- The unrestricted Ramsey threshold allowing `x = 1` or `y = 1` in `{a, b, a+b, x, y, x*y}`. -/
noncomputable def sumEqProdUnrestrictedRamsey (r : ℕ) : ℕ :=
  sInf {N : ℕ | IsSumEqProdUnrestrictedRamsey N r}

/-- Definitional unfolding of `sumEqProdUnrestrictedRamsey`. -/
lemma sumEqProdUnrestrictedRamsey_def (r : ℕ) :
    sumEqProdUnrestrictedRamsey r = sInf {N : ℕ | IsSumEqProdUnrestrictedRamsey N r} := by rfl

/-- Multiplicative Schur Ramsey predicate on `{2, ..., N}` (`main.tex:156`): every `r`-coloring of
`{2, ..., N}` admits a monochromatic `{x, y, x * y} ⊆ {2, ..., N}`. -/
def IsMulSchurRamsey (N r : ℕ) : Prop :=
  ∀ c : Finset.Icc 2 N → Fin r,
    ∃ (col : Fin r) (x y : ℕ) (hx : x ∈ Finset.Icc 2 N) (hy : y ∈ Finset.Icc 2 N)
      (hxy : x * y ∈ Finset.Icc 2 N),
      c ⟨x, hx⟩ = col ∧ c ⟨y, hy⟩ = col ∧ c ⟨x * y, hxy⟩ = col

/-- Definitional unfolding of `IsMulSchurRamsey`. -/
lemma isMulSchurRamsey_def (N r : ℕ) :
    IsMulSchurRamsey N r =
      ∀ c : Finset.Icc 2 N → Fin r,
        ∃ (col : Fin r) (x y : ℕ) (hx : x ∈ Finset.Icc 2 N) (hy : y ∈ Finset.Icc 2 N)
          (hxy : x * y ∈ Finset.Icc 2 N),
          c ⟨x, hx⟩ = col ∧ c ⟨y, hy⟩ = col ∧ c ⟨x * y, hxy⟩ = col := by rfl

@[simp, grind =]
theorem isMulSchurRamsey_iff {N r : ℕ} :
    IsMulSchurRamsey N r ↔
      ∀ c : Finset.Icc 2 N → Fin r,
        ∃ (col : Fin r) (x y : ℕ) (hx : x ∈ Finset.Icc 2 N) (hy : y ∈ Finset.Icc 2 N)
          (hxy : x * y ∈ Finset.Icc 2 N),
          c ⟨x, hx⟩ = col ∧ c ⟨y, hy⟩ = col ∧ c ⟨x * y, hxy⟩ = col := by rfl

/-- Monotonicity of `IsMulSchurRamsey` in the interval upper bound `N`. -/
theorem IsMulSchurRamsey.mono {M N r : ℕ} (hM : IsMulSchurRamsey M r) (hMN : M ≤ N) :
    IsMulSchurRamsey N r := by
  intro c
  let cM : Finset.Icc 2 M → Fin r := fun u ↦ c ⟨u.1, Finset.Icc_subset_Icc_right hMN u.2⟩
  obtain ⟨col, x, y, hx, hy, hxy, hcx, hcy, hcxy⟩ := hM cM
  exact ⟨col, x, y, Finset.Icc_subset_Icc_right hMN hx, Finset.Icc_subset_Icc_right hMN hy,
    Finset.Icc_subset_Icc_right hMN hxy, hcx, hcy, hcxy⟩

/-- Equivalence between `IsMulSchurRamsey N r` on `Finset.Icc 2 N → Fin r` and global colorings
`ℕ → Fin r` paired with `2 ≤ N`. -/
theorem isMulSchurRamsey_iff_nat {N r : ℕ} :
    IsMulSchurRamsey N r ↔
      2 ≤ N ∧ ∀ c : ℕ → Fin r, ∃ x y : ℕ,
        x ∈ Finset.Icc 2 N ∧ y ∈ Finset.Icc 2 N ∧ x * y ∈ Finset.Icc 2 N ∧
          c x = c y ∧ c y = c (x * y) := by
  constructor
  · intro h
    have h2 : 2 ≤ N := by
      by_contra! hlt
      have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
      obtain ⟨_, x, _, hx, _, _, _, _, _⟩ :=
        h (fun u ↦ (Finset.notMem_empty u.1 (hemp ▸ u.2)).elim)
      exact Finset.notMem_empty x (hemp ▸ hx)
    refine ⟨h2, fun c ↦ ?_⟩
    obtain ⟨col, x, y, hx, hy, hxy, hcx, hcy, hcxy⟩ := h (fun u ↦ c u.1)
    exact ⟨x, y, hx, hy, hxy, hcx.trans hcy.symm, hcy.trans hcxy.symm⟩
  · rintro ⟨h2, h⟩ c
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Fin.elim0 (c ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, h2⟩⟩)
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      let cNat : ℕ → Fin r := fun z ↦
        if hz : z ∈ Finset.Icc 2 N then c ⟨z, hz⟩ else ⟨0, hr⟩
      obtain ⟨x, y, hx, hy, hxy, h1, h2'⟩ := h cNat
      simp only [cNat, hx, hy, hxy, ↓reduceDIte] at h1 h2'
      exact ⟨c ⟨y, hy⟩, x, y, hx, hy, hxy, h1, rfl, h2'.symm⟩

/-- The `r`-color multiplicative Schur number $S_\times(r)$ (`main.tex:156`), defined as the least
`N` such that every `r`-coloring of `{2, ..., N}` contains a monochromatic `{x, y, x * y}`. -/
noncomputable def mulSchurNumber (r : ℕ) : ℕ :=
  sInf {N : ℕ | IsMulSchurRamsey N r}

/-- Definitional unfolding of `mulSchurNumber`. -/
lemma mulSchurNumber_def (r : ℕ) :
    mulSchurNumber r = sInf {N : ℕ | IsMulSchurRamsey N r} := by rfl

end Papers.arxiv_2408_11591
