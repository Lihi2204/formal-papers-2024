module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Probabilistic Lower Bound for Partite Canonical Ramsey Numbers

Finite-palette counting proof of the $(t^k - 1)$-colour lower bound on partite Erdős–Rado numbers
and its asymptotic $(1 - o(1)) t^{k-1}$ exponent form, formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado`: finite
  $(t^k - 1)$-colour union-bound inequality
  $(t^k - 1)^{t^k - t^{k-1}} \le 2^k n^{kt}$ whenever `IsPartiteErdosRado k n t` holds for
  $k \ge 1$ and $t \ge 2$.
- `Papers.arxiv_2411_16218.pow_sub_one_le_two_mul_erdosRadoPartite`: root-cancelled explicit
  lower bound $(t - 1)^{t^{k-1} - t^{k-2}} \le 2 \cdot \mathrm{ER}(K^{(k)}_{t,\dots,t})$ for
  $k \ge 2$ and $t \ge 2$.
- `Papers.arxiv_2411_16218.erdosRadoPartite_ge_rpow_sub`,
  `Papers.arxiv_2411_16218.multipartiteErdosRado_ge_rpow_sub`: for every $k \ge 1$ and
  $\varepsilon > 0$, $\mathrm{ER}(K^{(k)}_{t,\dots,t}) \ge t^{(1 - \varepsilon) t^{k-1}}$ for all
  sufficiently large $t$.
- `Papers.arxiv_2411_16218.exists_tendsto_zero_erdosRadoPartite_ge`,
  `Papers.arxiv_2411_16218.exists_tendsto_zero_multipartiteErdosRado_ge`: asymptotic $o(1) \to 0$
  formulation $\mathrm{ER}(K^{(k)}_{t,\dots,t}) \ge t^{(1 - o(1)) t^{k-1}}$ as $t \to \infty$.
- `Papers.arxiv_2411_16218.lowerBound_nonvacuous`: concrete non-vacuity check of the counting
  lower bound at $k = 2$, $t = 2$.

## Source correspondence

Corresponds to `canonical-partite.tex`, Section 1 (lines 400–406):
- Equation (1.1):
  `pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado`,
  `pow_sub_one_le_two_mul_erdosRadoPartite`,
  `erdosRadoPartite_ge_rpow_sub`,
  `multipartiteErdosRado_ge_rpow_sub`,
  `exists_tendsto_zero_erdosRadoPartite_ge`,
  `exists_tendsto_zero_multipartiteErdosRado_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_16218

/-! ### 1. Finite $(t^k - 1)$-Colour Counting Lower Bound -/

private lemma nat_choose_le_pow : ∀ n t : ℕ, n.choose t ≤ n ^ t
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 1 => by simp
  | n + 1, s + 2 => by
      rw [Nat.choose_succ_succ]
      have ih1 := nat_choose_le_pow n (s + 1)
      have ih2 := nat_choose_le_pow n (s + 2)
      have hsum : n ^ (s + 1) + n ^ (s + 2) = n ^ (s + 1) * (n + 1) := by ring
      have hpow : n ^ (s + 1) * (n + 1) ≤ (n + 1) ^ (s + 1) * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) (s + 1))
      calc n.choose (s + 1) + n.choose (s + 2)
          ≤ n ^ (s + 1) + n ^ (s + 2) := Nat.add_le_add ih1 ih2
        _ = n ^ (s + 1) * (n + 1) := hsum
        _ ≤ (n + 1) ^ (s + 1) * (n + 1) := hpow
        _ = (n + 1) ^ (s + 2) := by ring

private lemma not_isCanonicalBox_univ_fin_palette {k n t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    {U : Fin k → Finset (Fin n)} (hU : ∀ i : Fin k, #(U i) = t)
    (ϕ : (Fin k → Fin n) → Fin (t ^ k - 1)) :
    ¬ Finset.IsCanonicalBox Finset.univ (fun e ↦ (ϕ e).1) U := by
  intro hcan
  let E_U : Finset (Fin k → Fin n) := Fintype.piFinset U
  have hcard_EU : #E_U = t ^ k := by
    rw [Fintype.card_piFinset]
    simp [hU]
  have hinj : Set.InjOn ϕ (E_U : Set (Fin k → Fin n)) := by
    intro e₁ he₁ e₂ he₂ hcol
    have he₁U : ∀ i : Fin k, e₁ i ∈ U i := Fintype.mem_piFinset.mp (Finset.mem_coe.mp he₁)
    have he₂U : ∀ i : Fin k, e₂ i ∈ U i := Fintype.mem_piFinset.mp (Finset.mem_coe.mp he₂)
    have hval : (ϕ e₁).1 = (ϕ e₂).1 := congrArg Fin.val hcol
    have hall := (Finset.isCanonicalBox_iff.mp hcan he₁U he₂U).mp hval
    funext i
    exact hall i (Finset.mem_univ i)
  have hle : #E_U ≤ #(Finset.univ : Finset (Fin (t ^ k - 1))) :=
    Finset.card_le_card_of_injOn ϕ
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [hcard_EU, Finset.card_univ, Fintype.card_fin] at hle
  have htk_ge : 2 ≤ t ^ k := by
    calc 2 ≤ t := ht
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

private lemma card_canonicalBox_filter_le {k n t q : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (htn : t ≤ n) (hq : 1 ≤ q) {U : Fin k → Finset (Fin n)} (hU : ∀ i : Fin k, #(U i) = t)
    {J : Finset (Fin k)} (hJne : J ≠ Finset.univ)
    [DecidablePred fun ϕ : (Fin k → Fin n) → Fin q ↦
      Finset.IsCanonicalBox J (fun e ↦ (ϕ e).1) U] :
    #(Finset.univ.filter fun ϕ : (Fin k → Fin n) → Fin q ↦
        Finset.IsCanonicalBox J (fun e ↦ (ϕ e).1) U) ≤
      q ^ (n ^ k - (t ^ k - t ^ (k - 1))) := by
  classical
  have hU_ne : ∀ i : Fin k, (U i).Nonempty := fun i ↦
    Finset.card_pos.mp (by
      rw [hU i]
      omega)
  let u₀ : Fin k → Fin n := fun i ↦ (hU_ne i).choose
  have hu₀ : ∀ i : Fin k, u₀ i ∈ U i := fun i ↦ (hU_ne i).choose_spec
  let E_U : Finset (Fin k → Fin n) := Fintype.piFinset U
  have hcard_EU : #E_U = t ^ k := by
    rw [Fintype.card_piFinset]
    simp [hU]
  let R : Finset (Fin k → Fin n) :=
    Fintype.piFinset fun i : Fin k ↦ if i ∈ J then U i else {u₀ i}
  have hR_sub : R ⊆ E_U := by
    intro e he
    rw [Fintype.mem_piFinset] at he ⊢
    intro i
    have hi := he i
    split_ifs at hi
    · exact hi
    · rw [Finset.mem_singleton] at hi
      rw [hi]
      exact hu₀ i
  have hcard_R : #R = t ^ #J := by
    rw [Fintype.card_piFinset]
    have hite : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        #(if i ∈ J then U i else {u₀ i}) = if i ∈ J then t else 1 := by
      intro i _
      split_ifs
      · exact hU i
      · exact Finset.card_singleton (u₀ i)
    rw [Finset.prod_congr rfl hite, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  let D : Finset (Fin k → Fin n) := (Finset.univ \ E_U) ∪ R
  have hdisj : Disjoint (Finset.univ \ E_U) R := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact (Finset.mem_sdiff.mp he₁).2 (hR_sub he₂)
  have htk_le_nk : t ^ k ≤ n ^ k := Nat.pow_le_pow_left htn k
  have hcard_D : #D = n ^ k - t ^ k + t ^ #J := by
    have hsdiff : #(Finset.univ \ E_U) + #E_U = #(Finset.univ : Finset (Fin k → Fin n)) :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E_U)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard_EU] at hsdiff
    have hsdiff_eq : #(Finset.univ \ E_U) = n ^ k - t ^ k := by omega
    rw [Finset.card_union_of_disjoint hdisj, hsdiff_eq, hcard_R]
  let B : Finset ((Fin k → Fin n) → Fin q) :=
    Finset.univ.filter fun ϕ ↦ Finset.IsCanonicalBox J (fun e ↦ (ϕ e).1) U
  let T : Finset (↥D → Fin q) := Fintype.piFinset fun _ : ↥D ↦ Finset.univ
  have hcard_T : #T = q ^ #D := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_coe]
  have hle_T : #B ≤ #T := by
    refine Finset.card_le_card_of_injOn (fun ϕ d ↦ ϕ d.1)
      (fun _ _ ↦ Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _)) ?_
    intro ϕ₁ hϕ₁ ϕ₂ hϕ₂ hres
    have hcan₁ : Finset.IsCanonicalBox J (fun e ↦ (ϕ₁ e).1) U :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hϕ₁)).2
    have hcan₂ : Finset.IsCanonicalBox J (fun e ↦ (ϕ₂ e).1) U :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hϕ₂)).2
    funext e
    by_cases he : e ∈ E_U
    · let e' : Fin k → Fin n := fun i ↦ if i ∈ J then e i else u₀ i
      have heU : ∀ i : Fin k, e i ∈ U i := Fintype.mem_piFinset.mp he
      have he'_R : e' ∈ R := by
        rw [Fintype.mem_piFinset]
        intro i
        dsimp only [e']
        split_ifs
        · exact heU i
        · exact Finset.mem_singleton_self (u₀ i)
      have he'_U : ∀ i : Fin k, e' i ∈ U i := Fintype.mem_piFinset.mp (hR_sub he'_R)
      have he'_D : e' ∈ D := Finset.mem_union_right _ he'_R
      have hmid : ϕ₁ e' = ϕ₂ e' := congrFun hres ⟨e', he'_D⟩
      have hagree : ∀ j ∈ J, e j = e' j := by
        intro j hj
        simp [e', hj]
      have h1 : ϕ₁ e = ϕ₁ e' :=
        Fin.ext ((Finset.isCanonicalBox_iff.mp hcan₁ heU he'_U).mpr hagree)
      have h2 : ϕ₂ e = ϕ₂ e' :=
        Fin.ext ((Finset.isCanonicalBox_iff.mp hcan₂ heU he'_U).mpr hagree)
      exact h1.trans (hmid.trans h2.symm)
    · have he_D : e ∈ D :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩)
      exact congrFun hres ⟨e, he_D⟩
  have hJk : #J < k :=
    lt_of_le_of_ne ((Finset.card_le_univ J).trans_eq (Fintype.card_fin k))
      fun heq ↦ hJne (Finset.eq_univ_of_card J (heq.trans (Fintype.card_fin k).symm))
  have htJ_le : t ^ #J ≤ t ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have htkm1_le : t ^ (k - 1) ≤ t ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp_le : #D ≤ n ^ k - (t ^ k - t ^ (k - 1)) := by
    rw [hcard_D]
    omega
  exact (hle_T.trans_eq hcard_T).trans (Nat.pow_le_pow_right hq hexp_le)

/-- Counting lower bound from $(t^k - 1)$-colourings: if $1 \le k$, $2 \le t$, and
`IsPartiteErdosRado k n t` holds, then $(t^k - 1)^{t^k - t^{k-1}} \le 2^k n^{kt}$. -/
theorem pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado {k n t : ℕ}
    (hk : 1 ≤ k) (ht : 2 ≤ t) (h : IsPartiteErdosRado k n t) :
    (t ^ k - 1) ^ (t ^ k - t ^ (k - 1)) ≤ 2 ^ k * n ^ (k * t) := by
  classical
  have hmp : Nat.IsMultipartiteErdosRado k n t :=
    isPartiteErdosRado_iff_isMultipartiteErdosRado.mp h
  have htn : t ≤ n := Nat.le_of_isMultipartiteErdosRado hk hmp
  let q : ℕ := t ^ k - 1
  have htk_ge : 2 ≤ t ^ k := by
    calc 2 ≤ t := ht
      _ = t ^ 1 := (pow_one t).symm
      _ ≤ t ^ k := Nat.pow_le_pow_right (by omega) hk
  have hq : 1 ≤ q := by omega
  let boxes : Finset (Fin k → Finset (Fin n)) :=
    Fintype.piFinset fun _ : Fin k ↦ (Finset.univ : Finset (Fin n)).powersetCard t
  let S_proper : Finset (Finset (Fin k)) := Finset.univ.erase Finset.univ
  let idx : Finset ((Fin k → Finset (Fin n)) × Finset (Fin k)) := boxes ×ˢ S_proper
  let B : (Fin k → Finset (Fin n)) × Finset (Fin k) → Finset ((Fin k → Fin n) → Fin q) :=
    fun p ↦ Finset.univ.filter fun ϕ ↦ Finset.IsCanonicalBox p.2 (fun e ↦ (ϕ e).1) p.1
  have hcov : (Finset.univ : Finset ((Fin k → Fin n) → Fin q)) ⊆ idx.biUnion B := by
    intro ϕ _
    obtain ⟨U, J, hU, hcan⟩ := Nat.isMultipartiteErdosRado_iff.mp hmp (fun e ↦ (ϕ e).1)
    have hJne : J ≠ Finset.univ := by
      intro hJu
      rw [hJu] at hcan
      exact not_isCanonicalBox_univ_fin_palette hk ht hU ϕ hcan
    have hU_mem : U ∈ boxes := by
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU i⟩
    have hJ_mem : J ∈ S_proper := Finset.mem_erase.mpr ⟨hJne, Finset.mem_univ J⟩
    exact Finset.mem_biUnion.mpr
      ⟨(U, J), Finset.mem_product.mpr ⟨hU_mem, hJ_mem⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ϕ, hcan⟩⟩
  have hcard_univ : #(Finset.univ : Finset ((Fin k → Fin n) → Fin q)) = q ^ (n ^ k) := by
    simp
  have hterm_le : ∀ p ∈ idx, #(B p) ≤ q ^ (n ^ k - (t ^ k - t ^ (k - 1))) := by
    intro p hp
    obtain ⟨hU_mem, hJ_mem⟩ := Finset.mem_product.mp hp
    have hU : ∀ i : Fin k, #(p.1 i) = t := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hU_mem i)).2
    have hJne : p.2 ≠ Finset.univ := (Finset.mem_erase.mp hJ_mem).1
    exact card_canonicalBox_filter_le hk ht htn hq hU hJne
  have hunion_le : q ^ (n ^ k) ≤ #idx * q ^ (n ^ k - (t ^ k - t ^ (k - 1))) := by
    calc q ^ (n ^ k)
        = #(Finset.univ : Finset ((Fin k → Fin n) → Fin q)) := hcard_univ.symm
      _ ≤ #(idx.biUnion B) := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ idx, #(B p) := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ idx, q ^ (n ^ k - (t ^ k - t ^ (k - 1))) := Finset.sum_le_sum hterm_le
      _ = #idx * q ^ (n ^ k - (t ^ k - t ^ (k - 1))) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hboxes_le : #boxes ≤ n ^ (k * t) := by
    have hcard_boxes : #boxes = (n.choose t) ^ k := by
      simp [boxes, Fintype.card_piFinset]
    rw [hcard_boxes]
    calc (n.choose t) ^ k
        ≤ (n ^ t) ^ k := Nat.pow_le_pow_left (nat_choose_le_pow n t) k
      _ = n ^ (t * k) := (pow_mul n t k).symm
      _ = n ^ (k * t) := by rw [Nat.mul_comm]
  have hS_le : #S_proper ≤ 2 ^ k := by
    calc #S_proper
        ≤ #(Finset.univ : Finset (Finset (Fin k))) := Finset.card_le_card (Finset.erase_subset _ _)
      _ = 2 ^ k := by simp
  have hidx_le : #idx ≤ 2 ^ k * n ^ (k * t) := by
    rw [Finset.card_product, Nat.mul_comm]
    exact Nat.mul_le_mul hS_le hboxes_le
  have htk_le_nk : t ^ k ≤ n ^ k := Nat.pow_le_pow_left htn k
  have hd_le_nk : t ^ k - t ^ (k - 1) ≤ n ^ k := by omega
  have hsplit_nk : n ^ k = (t ^ k - t ^ (k - 1)) + (n ^ k - (t ^ k - t ^ (k - 1))) := by omega
  let rem : ℕ := q ^ (n ^ k - (t ^ k - t ^ (k - 1)))
  have hrem_pos : 0 < rem := Nat.pow_pos hq
  have hmul_le : q ^ (t ^ k - t ^ (k - 1)) * rem ≤ (2 ^ k * n ^ (k * t)) * rem := by
    calc q ^ (t ^ k - t ^ (k - 1)) * rem
        = q ^ ((t ^ k - t ^ (k - 1)) + (n ^ k - (t ^ k - t ^ (k - 1)))) := (pow_add _ _ _).symm
      _ = q ^ (n ^ k) := by rw [← hsplit_nk]
      _ ≤ #idx * rem := hunion_le
      _ ≤ (2 ^ k * n ^ (k * t)) * rem := Nat.mul_le_mul_right rem hidx_le
  exact Nat.le_of_mul_le_mul_right hmul_le hrem_pos

/-- Root-cancelled explicit lower bound for $k \ge 2$ and $t \ge 2$:
$(t - 1)^{t^{k-1} - t^{k-2}} \le 2 \cdot \mathrm{erdosRadoPartite}\ k\ t$. -/
theorem pow_sub_one_le_two_mul_erdosRadoPartite {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (t - 1) ^ (t ^ (k - 1) - t ^ (k - 2)) ≤ 2 * erdosRadoPartite k t := by
  let n : ℕ := erdosRadoPartite k t
  have hER : IsPartiteErdosRado k n t := isPartiteErdosRado_erdosRadoPartite k t
  have hcount := pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado (by omega) ht hER
  have htm1_pow : (t - 1) ^ k ≤ t ^ k - 1 := by
    have hlt : (t - 1) ^ k < t ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hk_pow : ((t - 1) ^ (t ^ k - t ^ (k - 1))) ^ k ≤ (2 * n ^ t) ^ k := by
    calc ((t - 1) ^ (t ^ k - t ^ (k - 1))) ^ k
        = (t - 1) ^ ((t ^ k - t ^ (k - 1)) * k) := (pow_mul _ _ _).symm
      _ = (t - 1) ^ (k * (t ^ k - t ^ (k - 1))) := by rw [Nat.mul_comm]
      _ = ((t - 1) ^ k) ^ (t ^ k - t ^ (k - 1)) := pow_mul _ _ _
      _ ≤ (t ^ k - 1) ^ (t ^ k - t ^ (k - 1)) := Nat.pow_le_pow_left htm1_pow _
      _ ≤ 2 ^ k * n ^ (k * t) := hcount
      _ = 2 ^ k * (n ^ t) ^ k := by
          rw [Nat.mul_comm k t, pow_mul]
      _ = (2 * n ^ t) ^ k := (mul_pow 2 (n ^ t) k).symm
  have hstep1 : (t - 1) ^ (t ^ k - t ^ (k - 1)) ≤ 2 * n ^ t :=
    (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hk_pow
  have hexp_eq : (t ^ (k - 1) - t ^ (k - 2)) * t = t ^ k - t ^ (k - 1) := by
    have h1 : t ^ (k - 1) * t = t ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    have h2 : t ^ (k - 2) * t = t ^ (k - 1) := by
      rw [← pow_succ]
      congr 1
      omega
    rw [Nat.sub_mul, h1, h2]
  have h2_le : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht_pow : ((t - 1) ^ (t ^ (k - 1) - t ^ (k - 2))) ^ t ≤ (2 * n) ^ t := by
    calc ((t - 1) ^ (t ^ (k - 1) - t ^ (k - 2))) ^ t
        = (t - 1) ^ ((t ^ (k - 1) - t ^ (k - 2)) * t) := (pow_mul _ _ _).symm
      _ = (t - 1) ^ (t ^ k - t ^ (k - 1)) := by rw [hexp_eq]
      _ ≤ 2 * n ^ t := hstep1
      _ ≤ 2 ^ t * n ^ t := Nat.mul_le_mul_right (n ^ t) h2_le
      _ = (2 * n) ^ t := (mul_pow 2 n t).symm
  exact (Nat.pow_le_pow_iff_left (by omega : t ≠ 0)).mp ht_pow

/-! ### 2. Asymptotic Lower Bound $(1 - o(1)) t^{k-1}$ -/

/-- For every $k \ge 1$ and $\varepsilon > 0$,
$\mathrm{erdosRadoPartite}\ k\ t \ge t^{(1 - \varepsilon) t^{k-1}}$ for all sufficiently large
$t$. -/
theorem erdosRadoPartite_ge_rpow_sub {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      (t : ℝ) ^ ((1 - ε) * (t : ℝ) ^ (k - 1)) ≤ (erdosRadoPartite k t : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, fun t ht ↦ ?_⟩
    have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hexp_le : (1 - ε) * (t : ℝ) ^ (1 - 1) ≤ 1 := by
      simp only [Nat.sub_self, pow_zero, mul_one]
      linarith
    calc (t : ℝ) ^ ((1 - ε) * (t : ℝ) ^ (1 - 1))
        ≤ (t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htR hexp_le
      _ = (t : ℝ) := Real.rpow_one (t : ℝ)
      _ ≤ (erdosRadoPartite 1 t : ℝ) := by exact_mod_cast le_erdosRadoPartite (le_refl 1)
  · let η : ℝ := min (ε / 3) (1 / 3)
    have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
    have hη_le_third : η ≤ 1 / 3 := min_le_right _ _
    have h3η_le : 3 * η ≤ ε := by
      have hle : η ≤ ε / 3 := min_le_left _ _
      linarith
    let T : ℕ := max 4 (max (Nat.ceil ((2 : ℝ) ^ (1 / η))) (Nat.ceil (1 / η)))
    refine ⟨T, fun t ht ↦ ?_⟩
    have ht4 : 4 ≤ t := le_trans (le_max_left _ _) ht
    have ht2 : 2 ≤ t := by omega
    have ht1 : 1 ≤ t := by omega
    have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
    have ht_pow_ceil : Nat.ceil ((2 : ℝ) ^ (1 / η)) ≤ t :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    have ht_pow_ge : (2 : ℝ) ^ (1 / η) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ht_pow_ceil)
    have ht_eta_ge2 : (2 : ℝ) ≤ (t : ℝ) ^ η := by
      have hr := Real.rpow_le_rpow (by positivity) ht_pow_ge hη_pos.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη_pos.ne', Real.rpow_one] at hr
      exact hr
    have ht_sub_ge : (t : ℝ) ^ (1 - η) ≤ ((t - 1 : ℕ) : ℝ) := by
      have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht1, Nat.cast_one]
      rw [hcast]
      have hprod : (t : ℝ) ^ (1 - η) * (t : ℝ) ^ η = (t : ℝ) := by
        rw [← Real.rpow_add ht_pos, sub_add_cancel, Real.rpow_one]
      have hmul2 : (t : ℝ) ^ (1 - η) * 2 ≤ (t : ℝ) := by
        calc (t : ℝ) ^ (1 - η) * 2
            ≤ (t : ℝ) ^ (1 - η) * (t : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left ht_eta_ge2 (Real.rpow_nonneg ht_pos.le _)
          _ = (t : ℝ) := hprod
      linarith
    have ht_inv_ceil : Nat.ceil (1 / η) ≤ t :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
    have ht_inv_ge : 1 / η ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ht_inv_ceil)
    have hinv_t_le : 1 / (t : ℝ) ≤ η := by
      have hmul : 1 ≤ η * (t : ℝ) := by
        have := mul_le_mul_of_nonneg_left ht_inv_ge hη_pos.le
        rwa [mul_one_div_cancel hη_pos.ne'] at this
      exact (div_le_iff₀ ht_pos).mpr hmul
    let E : ℕ := t ^ (k - 1) - t ^ (k - 2)
    have hE_cast : (E : ℝ) = (1 - 1 / (t : ℝ)) * (t : ℝ) ^ (k - 1) := by
      have hle_pow : t ^ (k - 2) ≤ t ^ (k - 1) := Nat.pow_le_pow_right ht1 (by omega)
      have hsplit : (t : ℝ) ^ (k - 1) = (t : ℝ) ^ (k - 2) * (t : ℝ) := by
        have hksub : k - 1 = (k - 2) + 1 := by omega
        rw [hksub, pow_succ]
      dsimp only [E]
      rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, hsplit]
      field_simp [ht_pos.ne']
    have htk1_pos : (1 : ℝ) ≤ (t : ℝ) ^ (k - 1) := one_le_pow₀ ht_ge1
    have hE_ge : (1 - η) * (t : ℝ) ^ (k - 1) ≤ (E : ℝ) := by
      rw [hE_cast]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hE_nonneg : 0 ≤ (E : ℝ) := Nat.cast_nonneg E
    have hroot := pow_sub_one_le_two_mul_erdosRadoPartite hk2 ht2
    have hrootR : (((t - 1) ^ E : ℕ) : ℝ) ≤ 2 * (erdosRadoPartite k t : ℝ) := by
      exact_mod_cast hroot
    have hpow_step : (t : ℝ) ^ ((1 - 2 * η) * (t : ℝ) ^ (k - 1)) ≤ (((t - 1) ^ E : ℕ) : ℝ) := by
      have hsq_ge : 1 - 2 * η ≤ (1 - η) * (1 - η) := by nlinarith [sq_nonneg η]
      have hexp1 : (1 - 2 * η) * (t : ℝ) ^ (k - 1) ≤ (1 - η) * ((1 - η) * (t : ℝ) ^ (k - 1)) := by
        calc (1 - 2 * η) * (t : ℝ) ^ (k - 1)
            ≤ ((1 - η) * (1 - η)) * (t : ℝ) ^ (k - 1) :=
              mul_le_mul_of_nonneg_right hsq_ge (by positivity)
          _ = (1 - η) * ((1 - η) * (t : ℝ) ^ (k - 1)) := by ring
      have hexp2 : (1 - η) * ((1 - η) * (t : ℝ) ^ (k - 1)) ≤ (1 - η) * (E : ℝ) :=
        mul_le_mul_of_nonneg_left hE_ge (by linarith)
      calc (t : ℝ) ^ ((1 - 2 * η) * (t : ℝ) ^ (k - 1))
          ≤ (t : ℝ) ^ ((1 - η) * (E : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le ht_ge1 (hexp1.trans hexp2)
        _ = ((t : ℝ) ^ (1 - η)) ^ (E : ℝ) := Real.rpow_mul ht_pos.le (1 - η) (E : ℝ)
        _ ≤ (((t - 1 : ℕ) : ℝ)) ^ (E : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) ht_sub_ge hE_nonneg
        _ = (((t - 1 : ℕ) : ℝ)) ^ E := Real.rpow_natCast _ E
        _ = (((t - 1) ^ E : ℕ) : ℝ) := by
            push_cast
            rfl
    have hfactor2 : (2 : ℝ) ≤ (t : ℝ) ^ (η * (t : ℝ) ^ (k - 1)) := by
      have hexp_eta : η ≤ η * (t : ℝ) ^ (k - 1) := le_mul_of_one_le_right hη_pos.le htk1_pos
      exact ht_eta_ge2.trans (Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_eta)
    have hfinal2 :
        2 * (t : ℝ) ^ ((1 - ε) * (t : ℝ) ^ (k - 1)) ≤ 2 * (erdosRadoPartite k t : ℝ) := by
      have hexp_eps : (1 - ε) * (t : ℝ) ^ (k - 1) ≤ (1 - 3 * η) * (t : ℝ) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc 2 * (t : ℝ) ^ ((1 - ε) * (t : ℝ) ^ (k - 1))
          ≤ 2 * (t : ℝ) ^ ((1 - 3 * η) * (t : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_eps) (by norm_num)
        _ ≤ (t : ℝ) ^ (η * (t : ℝ) ^ (k - 1)) *
              (t : ℝ) ^ ((1 - 3 * η) * (t : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hfactor2 (Real.rpow_nonneg ht_pos.le _)
        _ = (t : ℝ) ^ ((1 - 2 * η) * (t : ℝ) ^ (k - 1)) := by
            rw [← Real.rpow_add ht_pos]
            ring_nf
        _ ≤ (((t - 1) ^ E : ℕ) : ℝ) := hpow_step
        _ ≤ 2 * (erdosRadoPartite k t : ℝ) := hrootR
    linarith

/-- Multipartite bridge for the quantitative $(1 - \varepsilon) t^{k-1}$ lower bound. -/
theorem multipartiteErdosRado_ge_rpow_sub {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      (t : ℝ) ^ ((1 - ε) * (t : ℝ) ^ (k - 1)) ≤ (Nat.multipartiteErdosRado k t : ℝ) := by
  obtain ⟨T₀, hT₀⟩ := erdosRadoPartite_ge_rpow_sub hk hε
  refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  rw [← erdosRadoPartite_eq_multipartiteErdosRado hk ht1]
  exact hT₀ t htT₀

/-- Asymptotic $o(1) \to 0$ formulation of the lower bound: for every $k \ge 1$, there exists a
function $f : \mathbb{N} \to \mathbb{R}$ with $\lim_{t \to \infty} f(t) = 0$ such that
$\mathrm{erdosRadoPartite}\ k\ t \ge t^{(1 - f(t)) t^{k-1}}$ for all $t \ge 2$. -/
theorem exists_tendsto_zero_erdosRadoPartite_ge {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ t : ℕ, 2 ≤ t →
        (t : ℝ) ^ ((1 - f t) * (t : ℝ) ^ (k - 1)) ≤ (erdosRadoPartite k t : ℝ) := by
  let f : ℕ → ℝ := fun t ↦
    if t < 2 then 0
    else max 0 (1 - Real.log (erdosRadoPartite k t : ℝ) / ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ)))
  refine ⟨f, ?_, fun t ht ↦ ?_⟩
  · rw [tendsto_order]
    refine ⟨fun b hb ↦ Filter.Eventually.of_forall fun t ↦ ?_, fun b hb ↦ ?_⟩
    · have hf_nonneg : 0 ≤ f t := by
        dsimp only [f]
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      exact hb.trans_le hf_nonneg
    · obtain ⟨T₀, hT₀⟩ := erdosRadoPartite_ge_rpow_sub hk (half_pos hb)
      refine Filter.eventually_atTop.mpr ⟨max T₀ 2, fun t ht ↦ ?_⟩
      have htT₀ : T₀ ≤ t := le_trans (le_max_left _ _) ht
      have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
      have htnot : ¬ t < 2 := by omega
      have ht1_lt : (1 : ℝ) < (t : ℝ) := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht1_lt
      have hden_pos : 0 < (t : ℝ) ^ (k - 1) * Real.log (t : ℝ) :=
        mul_pos (pow_pos ht_pos _) hlog_pos
      have hER_pos : (0 : ℝ) < (erdosRadoPartite k t : ℝ) :=
        Nat.cast_pos.mpr (erdosRadoPartite_pos hk (by omega))
      have hbound := hT₀ t htT₀
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos ht_pos _) hbound
      rw [Real.log_rpow ht_pos] at hlog_le
      have hdiv_ge : 1 - b / 2 ≤
          Real.log (erdosRadoPartite k t : ℝ) / ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ)) := by
        rw [le_div_iff₀ hden_pos]
        linarith
      have hsub_le :
          1 - Real.log (erdosRadoPartite k t : ℝ) / ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ)) ≤
            b / 2 := by linarith
      have hf_eq : f t =
          max 0 (1 - Real.log (erdosRadoPartite k t : ℝ) /
            ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ))) :=
        ite_eq_right_iff.mpr fun h ↦ (htnot h).elim
      rw [hf_eq]
      exact (max_le (half_pos hb).le hsub_le).trans_lt (half_lt_self hb)
  · have htnot : ¬ t < 2 := by omega
    have ht1_lt : (1 : ℝ) < (t : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (t : ℝ) := Real.log_pos ht1_lt
    have hden_pos : 0 < (t : ℝ) ^ (k - 1) * Real.log (t : ℝ) :=
      mul_pos (pow_pos ht_pos _) hlog_pos
    have hER_pos : (0 : ℝ) < (erdosRadoPartite k t : ℝ) :=
      Nat.cast_pos.mpr (erdosRadoPartite_pos hk (by omega))
    have hf_eq : f t =
        max 0 (1 - Real.log (erdosRadoPartite k t : ℝ) /
          ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ))) :=
      ite_eq_right_iff.mpr fun h ↦ (htnot h).elim
    have hf_ge :
        1 - Real.log (erdosRadoPartite k t : ℝ) / ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ)) ≤
          f t := by
      rw [hf_eq]
      exact le_max_right _ _
    have h1f_le :
        1 - f t ≤
          Real.log (erdosRadoPartite k t : ℝ) / ((t : ℝ) ^ (k - 1) * Real.log (t : ℝ)) := by
      linarith
    have hmul_le :
        Real.log (t : ℝ) * ((1 - f t) * (t : ℝ) ^ (k - 1)) ≤
          Real.log (erdosRadoPartite k t : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right h1f_le hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at h1
      linarith
    rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_log hER_pos]
    exact Real.exp_le_exp.mpr hmul_le

/-- Multipartite bridge for the asymptotic $o(1) \to 0$ lower bound. -/
theorem exists_tendsto_zero_multipartiteErdosRado_ge {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ t : ℕ, 2 ≤ t →
        (t : ℝ) ^ ((1 - f t) * (t : ℝ) ^ (k - 1)) ≤ (Nat.multipartiteErdosRado k t : ℝ) := by
  obtain ⟨f, hf_lim, hf_ge⟩ := exists_tendsto_zero_erdosRadoPartite_ge hk
  refine ⟨f, hf_lim, fun t ht ↦ ?_⟩
  rw [← erdosRadoPartite_eq_multipartiteErdosRado hk (by omega)]
  exact hf_ge t ht

/-- Concrete non-vacuity check of the counting lower bound at $k = 2$, $t = 2$. -/
theorem lowerBound_nonvacuous :
    ∃ n : ℕ, IsPartiteErdosRado 2 n 2 ∧
      1 < (2 ^ 2 - 1) ^ (2 ^ 2 - 2 ^ (2 - 1)) ∧
      (2 ^ 2 - 1) ^ (2 ^ 2 - 2 ^ (2 - 1)) ≤ 2 ^ 2 * n ^ (2 * 2) := by
  refine ⟨erdosRadoPartite 2 2, isPartiteErdosRado_erdosRadoPartite 2 2, by norm_num, ?_⟩
  exact pow_sub_one_le_two_pow_mul_pow_of_isPartiteErdosRado (by norm_num) (by norm_num)
    (isPartiteErdosRado_erdosRadoPartite 2 2)

end Papers.arxiv_2411_16218
