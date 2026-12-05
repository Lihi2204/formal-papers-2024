module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2410_09476.PhaseBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 6.1: The Lollipop Graph and Separation of Colonization Times

Formalizes the undirected lollipop graph `L_n`, reusable path-prefix and clique-colonization phase
bounds, and Section 6.1 (*The two notions of time are different*) together with the lollipop-graph
real-time claim from *Discussion* of Lenka Kopfová and Josef Tkadlec, *"Colonization times in Moran
process on graphs"* (`arXiv:2410.09476v1`).

## Main declarations

* `Papers.arxiv_2410_09476.lollipopGraph`, `connected_lollipopGraph`,
  `degree_lollipopGraph_zero`, `degree_lollipopGraph_of_lt_sqrt`, `degree_lollipopGraph_sqrt`,
  `degree_lollipopGraph_of_sqrt_lt`: undirected lollipop graph `L_n` on `Fin n` and its vertex
  degrees.
* `Papers.arxiv_2410_09476.classicHittingTimeFrom_prefix_eq_sum`,
  `colonizationTimeFrom_le_of_clique_part`, `classicColonizationTime_ge_of_clique_part`,
  `classicColonizationTime_le_classicHittingTimeFrom_prefix_add`, `isTheta_lollipopCliqueHarmonic`,
  `isBigO_lollipopCliqueUpper`: path-prefix telescoping and clique-colonization phase bounds shared
  across undirected and directed lollipop graphs.
* `Papers.arxiv_2410_09476.hittingTimeFrom_lollipopGraph_prefix`,
  `colonizationTime_lollipopGraph_bounds`, `isTheta_colonizationTime_lollipopGraph`,
  `isTheta_realTime_lollipopGraph`: continuous colonization time `Θ(n √n)` and real time `Θ(√n)` on
  `L_n`.
* `Papers.arxiv_2410_09476.classicHittingTimeFrom_lollipopGraph_prefix`,
  `classicColonizationTime_lollipopGraph_bounds`, `isTheta_classicColonizationTime_lollipopGraph`,
  `exists_simpleGraph_colonizationTime_separation`: classic Moran colonization time `Θ(n log n)` on
  `L_n` and asymptotic separation between continuous and classic Moran colonization times.

## Source correspondence

* Discussion lollipop summary (`R(L_n, 0) = Θ(√n)`) —
  `arxiv.tex`, lines 457–492.
* Definition of the undirected lollipop graph `L_n` — `arxiv.tex`, lines 1075–1084.
* Section 6.1 and Theorem `\label{different times}` (`T(G_n, v) = Θ(n √n)` while
  `T_L(G_n, v) = Θ(n log n)`) — `arxiv.tex`, lines 1086–1128.

## Formalization Notes

* Proof of `\label{different times}` (`arxiv.tex`, line 1115):
  evaluates `1 + ∑_{i=2}^{√n} 2i` as `√n(√n - 1) - 1 = n - √n - 1`, with a sign error on `- 1`
  that underestimates the true value `√n(√n + 1) - 1 = n + √n - 1` by `2 √n` for every square
  `n ≥ 4` (e.g., at `n = 16`, true `19` vs. `11`; witnessed in
  `errata_lollipopGraph_prefix_ne_source_formula`). The sharp formula is proved in
  `classicHittingTimeFrom_lollipopGraph_prefix`.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter SimpleGraph

section ArithmeticAndSetHelpers

private lemma two_le_sqrt {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)

private lemma sqrt_lt_self {n : ℕ} (hn : 2 ≤ n) : Nat.sqrt n < n := by
  by_contra! hle; nlinarith [Nat.sqrt_le n]

private lemma sqrt_add_two_le {n : ℕ} (hn : 4 ≤ n) : Nat.sqrt n + 2 ≤ n := by
  rcases eq_or_lt_of_le (two_le_sqrt hn) with _ | _ <;> nlinarith [Nat.sqrt_le n]

private lemma sqrt_real_bounds {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  set m := Nat.sqrt n; have hm2 := two_le_sqrt hn
  have hle : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n)
  have hlt : (n : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
    exact_mod_cast (by simpa [sq] using (Nat.lt_succ_sqrt n).le.trans (by nlinarith))
  exact ⟨by linarith [Real.sqrt_le_iff.mpr ⟨by positivity, hlt⟩], Real.le_sqrt_of_sq_le hle⟩

private lemma harmonic_cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (harmonic k : ℝ) := by
  exact_mod_cast Finset.sum_nonneg (s := Finset.range k) fun _ _ ↦ by positivity

private lemma harmonic_cast_succ (a : ℕ) :
    (harmonic (a + 1) : ℝ) = (harmonic a : ℝ) + ((a + 1 : ℕ) : ℝ)⁻¹ := by simp [harmonic_succ]

private lemma harmonic_mono_le {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) :=
  Nat.le_induction le_rfl (fun m _ _ ↦ by
    linarith [harmonic_cast_succ m, show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ by positivity]) b hab

private lemma harmonic_le_two_sqrt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (harmonic k : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  set s := Real.sqrt (n : ℝ); have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hlk := Real.log_le_log (Nat.cast_pos.mpr hk1) (by exact_mod_cast hkn : (k : ℝ) ≤ (n : ℝ))
  have hln : Real.log (n : ℝ) ≤ 2 * (s - 1) := by
    rw [← hsq, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)]
  linarith [harmonic_le_one_add_log k]

private lemma isTheta_of_eventually_bounds {f g : ℕ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hfg : ∀ᶠ n in atTop, 0 ≤ g n ∧ c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) : f =Θ[atTop] g :=
  ⟨IsBigO.of_bound c₂ (hfg.mono fun _ ⟨hgn, hlo, hhi⟩ ↦ by
      rwa [Real.norm_of_nonneg ((mul_nonneg hc₁.le hgn).trans hlo), Real.norm_of_nonneg hgn]),
    IsBigO.of_bound c₁⁻¹ (hfg.mono fun _ ⟨hgn, hlo, _⟩ ↦ by
      rw [Real.norm_of_nonneg hgn, Real.norm_of_nonneg ((mul_nonneg hc₁.le hgn).trans hlo)]
      exact (le_inv_mul_iff₀ hc₁).mpr (by linarith))⟩

private lemma ncard_fin_lt {n k : ℕ} (hk : k ≤ n) : {w : Fin n | w.val < k}.ncard = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show {w : Fin n | w.val < k + 1} = insert ⟨k, hk⟩ {w : Fin n | w.val < k} by
      ext; simp [Fin.ext_iff]; omega,
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), ih (by omega)]

private lemma ncard_fin_ge {n k : ℕ} (hk : k ≤ n) : {w : Fin n | k ≤ w.val}.ncard = n - k := by
  have hs := Set.ncard_add_ncard_compl {w : Fin n | w.val < k}
  rw [show ({w : Fin n | w.val < k}ᶜ : Set (Fin n)) = {w : Fin n | k ≤ w.val} by ext; simp,
    ncard_fin_lt hk, Nat.card_fin] at hs; omega

private lemma ncard_fin_ge_ne {n k : ℕ} {u : Fin n} (hku : k ≤ u.val) :
    {w : Fin n | k ≤ w.val ∧ w ≠ u}.ncard = n - k - 1 := by
  have hc := Set.ncard_insert_of_notMem (a := u) (s := {w : Fin n | k ≤ w.val ∧ w ≠ u})
    (by simp) (Set.toFinite _)
  rw [show insert u {w : Fin n | k ≤ w.val ∧ w ≠ u} = {w : Fin n | k ≤ w.val} by
    ext; simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]; grind,
    ncard_fin_ge (hku.trans u.isLt.le)] at hc; omega

private lemma sum_indicator_one_eq_ncard {V : Type*} [Fintype V] (S : Set V) :
    ∑ u : V, S.indicator (fun _ ↦ (1 : ℝ)) u = (S.ncard : ℝ) := by
  classical simp [Set.indicator_apply, ← Set.ncard_coe_finset]

private lemma sum_range_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma prefix_chain_eq {n : ℕ} (hn : 4 ≤ n) (D : Digraph (Fin n)) {H : Set (Fin n) → ℝ}
    {c : ℕ → ℝ} {expP : Set (Fin n) → Fin n → ℝ} {gainP : Set (Fin n) → ℝ}
    (hgain_def : ∀ X, gainP X = ∑ w : Fin n, expP X w)
    (hexp_mem : ∀ X (w : Fin n), w ∈ X → expP X w = 0)
    (hexp_notMem : ∀ j < Nat.sqrt n, ∀ w ∉ {x : Fin n | x.val ≤ j},
      expP {x : Fin n | x.val ≤ j} w = (c j)⁻¹ * inMutantWeight D {x : Fin n | x.val ≤ j} w)
    (hc_pos : ∀ j < Nat.sqrt n, 0 < c j) (hzero : H {x : Fin n | x.val ≤ Nat.sqrt n} = 0)
    (hjump : ∀ j < Nat.sqrt n,
      {x : Fin n | x.val ≤ j} ∉ {Y : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ Y} →
      gainP {x : Fin n | x.val ≤ j} * H {x : Fin n | x.val ≤ j} =
        1 + ∑ w : Fin n, expP {x : Fin n | x.val ≤ j} w * H (insert w {x : Fin n | x.val ≤ j}))
    (hstep_adj : ∀ j (hj : j < Nat.sqrt n),
      D.Adj ⟨j, lt_trans hj (by nlinarith [Nat.sqrt_le n])⟩
        ⟨j + 1, by have := sqrt_lt_self (n := n) (by omega); omega⟩)
    (huniq : ∀ u w : Fin n, u.val < Nat.sqrt n → u.val < w.val → D.Adj u w → w.val = u.val + 1) :
    H {⟨0, by omega⟩} = ∑ j : Fin (Nat.sqrt n),
      c j.val * (D.outDegree ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩ : ℝ) := by
  set K := Nat.sqrt n
  have hKn : K < n := sqrt_lt_self (by omega)
  let S : ℕ → Set (Fin n) := fun j ↦ {x : Fin n | x.val ≤ j}
  let cost : ℕ → ℝ := fun j ↦ if hj : j < K then c j * (D.outDegree ⟨j, lt_trans hj hKn⟩ : ℝ) else 0
  have hstep : ∀ j < K, H (S j) - H (S (j + 1)) = cost j := fun j hj ↦ by
    let uj : Fin n := ⟨j, lt_trans hj hKn⟩
    let wj : Fin n := ⟨j + 1, by omega⟩
    have huS : uj ∈ S j := by simp [S, uj]
    have hwS_not : wj ∉ S j := by simp [S, wj]
    have huw : D.Adj uj wj := hstep_adj j hj
    have hadj_eq : ∀ u ∈ S j, ∀ w ∉ S j, D.Adj u w → u = uj ∧ w = wj := fun u hu w hw hadj ↦ by
      simp only [S, Set.mem_ofPred_eq, not_le] at hu hw
      have hw_eq := huniq u w (lt_of_le_of_lt hu hj) (lt_of_le_of_lt hu hw) hadj
      exact ⟨Fin.ext (by dsimp only [uj]; omega), Fin.ext (by dsimp only [wj]; omega)⟩
    have hexp_other : ∀ w : Fin n, w ≠ wj → expP (S j) w = 0 := fun w hne ↦ by
      by_cases hwS : w ∈ S j
      · exact hexp_mem (S j) w hwS
      · rw [hexp_notMem j hj w hwS, inMutantWeight_def, Finset.sum_eq_zero fun u _ ↦
          Set.indicator_of_notMem (fun h : u ∈ S j ∧ D.Adj u w ↦ hne (hadj_eq u h.1 w hwS h.2).2) _,
          mul_zero]
    have hin : inMutantWeight D (S j) wj = (D.outDegree uj : ℝ)⁻¹ := by
      rw [inMutantWeight_def, Finset.sum_eq_single uj
        (fun u _ hne ↦ Set.indicator_of_notMem
          (fun h : u ∈ S j ∧ D.Adj u wj ↦ hne (hadj_eq u h.1 wj hwS_not h.2).1) _)
        fun h ↦ (h (Finset.mem_univ _)).elim]
      exact Set.indicator_of_mem (show uj ∈ {u | u ∈ S j ∧ D.Adj u wj} from ⟨huS, huw⟩) _
    have hd_r : (0 : ℝ) < (D.outDegree uj : ℝ) :=
      Nat.cast_pos.mpr (Digraph.outDegree_pos_iff.mpr ⟨wj, huw⟩)
    have hexp_pos : 0 < expP (S j) wj := by
      rw [hexp_notMem j hj wj hwS_not, hin]; have := hc_pos j hj; positivity
    have hjmp : gainP (S j) * H (S j) = 1 + ∑ w : Fin n, expP (S j) w * H (insert w (S j)) :=
      hjump j hj fun hSB ↦ by
        have hmem := hSB ⟨K, hKn⟩ le_rfl; simp only [Set.mem_ofPred_eq] at hmem; omega
    have hins : insert wj (S j) = S (j + 1) := by
      ext; simp only [S, wj, Set.mem_insert_iff, Set.mem_ofPred_eq, Fin.ext_iff]; omega
    rw [hgain_def, Finset.sum_eq_single wj (fun w _ ↦ hexp_other w)
      (fun h ↦ (h (Finset.mem_univ _)).elim), Finset.sum_eq_single wj
      (fun w _ hne ↦ by simp [hexp_other w hne]) (fun h ↦ (h (Finset.mem_univ _)).elim),
      hins] at hjmp
    have hprod : expP (S j) wj * cost j = 1 := by
      simp only [cost, hj, ↓reduceDIte]
      rw [hexp_notMem j hj wj hwS_not, hin]; dsimp only [uj] at hd_r ⊢
      field_simp [(hc_pos j hj).ne', hd_r.ne']
    exact mul_left_cancel₀ hexp_pos.ne' (by linarith)
  have htel : ∀ m ≤ K, H (S 0) - H (S m) = ∑ j ∈ Finset.range m, cost j := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm), ← hstep m (Nat.lt_of_succ_le hm)]
      ring
  have hK := htel K le_rfl
  rw [show ({⟨0, by omega⟩} : Set (Fin n)) = S 0 by ext; simp [S, Fin.ext_iff]]
  rw [hzero, sub_zero, ← Fin.sum_univ_eq_sum_range] at hK
  exact hK.trans (Finset.sum_congr rfl fun j _ ↦ by simp only [cost, j.isLt, ↓reduceDIte])

end ArithmeticAndSetHelpers

section PrefixAndCliqueBounds

/-- Expected classic Moran hitting time from `{0}` until the prefix `{0, ..., √n}` is colonized on
any digraph `D` on `Fin n` (`4 ≤ n`) whose forward arcs out of `{0, ..., j}` (`j < √n`) step
exclusively from `j` to `j + 1`. -/
theorem classicHittingTimeFrom_prefix_eq_sum {n : ℕ} (hn : 4 ≤ n) (D : Digraph (Fin n))
    (hstart : IsStartingState D {⟨0, by omega⟩})
    (hstep : ∀ j (hj : j < Nat.sqrt n),
      D.Adj ⟨j, lt_trans hj (by nlinarith [Nat.sqrt_le n])⟩
        ⟨j + 1, by have := sqrt_lt_self (n := n) (by omega); omega⟩)
    (huniq : ∀ u w : Fin n, u.val < Nat.sqrt n → u.val < w.val → D.Adj u w → w.val = u.val + 1) :
    classicHittingTimeFrom D
      {X : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X} {⟨0, by omega⟩} =
      ∑ j : Fin (Nat.sqrt n), ((j.val + 1 : ℕ) : ℝ) *
        (D.outDegree ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩ : ℝ) :=
  prefix_chain_eq hn D (c := fun j ↦ ((j + 1 : ℕ) : ℝ))
    (classicGainProb_def _) (fun _ _ hw ↦ classicExpandProb_of_mem hw)
    (fun j hj _ hw ↦ by
      have := sqrt_lt_self (n := n) (by omega)
      rw [classicExpandProb_of_notMem hw,
        show {x : Fin n | x.val ≤ j} = {x : Fin n | x.val < j + 1} by ext; simp,
        ncard_fin_lt (by omega)])
    (fun _ _ ↦ by positivity) (classicHittingTimeFrom_eq_zero_of_mem fun _ hx ↦ hx)
    (fun _ _ hnotB ↦ classicHittingTimeFrom_jump_eq (fun _ _ ↦ trivial)
      (hstart.mono (Set.singleton_subset_iff.mpr (by simp))) hnotB)
    hstep huniq

/-- Upper bound `2 n H_{n - √n - 1}` on expected continuous Moran colonization time from any state
`Z` containing `{0, ..., √n}` on a digraph `D` on `Fin n` (`4 ≤ n`) whose suffix `{√n, ..., n - 1}`
forms a clique of out-degree at most `n - √n`. -/
theorem colonizationTimeFrom_le_of_clique_part {n : ℕ} (hn : 4 ≤ n)
    {D : Digraph (Fin n)} {Z : Set (Fin n)}
    (hcliq : ∀ u w : Fin n, Nat.sqrt n ≤ u.val → Nat.sqrt n ≤ w.val → u ≠ w → D.Adj u w)
    (hdeg : ∀ u : Fin n, Nat.sqrt n ≤ u.val → D.outDegree u ≤ n - Nat.sqrt n)
    (hZ : ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ Z) :
    colonizationTimeFrom D Z ≤ 2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) := by
  classical
  set m := Nat.sqrt n; set c := n - m; have hm_add := sqrt_add_two_le hn
  have hZ_start : IsStartingState D Z := isStartingState_iff.mpr fun w hwZ ↦ by
    have hmw : m < w.val := not_le.mp fun hle ↦ hwZ (hZ w hle)
    exact ⟨⟨m, by omega⟩, hZ _ le_rfl, Relation.ReflTransGen.single
      (hcliq _ w le_rfl hmw.le fun heq ↦ hmw.ne (congrArg Fin.val heq))⟩
  let Φ : Set (Fin n) → ℝ := fun X ↦ (n : ℝ) * ((harmonic (c - 1) : ℝ) -
    (harmonic (c - 1 - (Xᶜ).ncard) : ℝ) + (harmonic ((Xᶜ).ncard) : ℝ))
  have hr_bd : ∀ Y : Set (Fin n), (∀ x : Fin n, x.val ≤ m → x ∈ Y) → (Yᶜ).ncard ≤ c - 1 := by
    intro Y hY
    have h1 := Set.ncard_le_ncard (s := Yᶜ) (t := {w : Fin n | m + 1 ≤ w.val})
      (fun w hwY ↦ Nat.succ_le_of_lt (not_le.mp fun hle ↦ hwY (hY w hle))) (Set.toFinite _)
    rw [ncard_fin_ge (by omega : m + 1 ≤ n)] at h1; omega
  rw [colonizationTimeFrom_eq_hittingTimeFrom]
  refine (hittingTimeFrom_le_of_step (D := D) (B := {Set.univ}) (I := Set.univ) (M₀ := Z) (Φ := Φ)
    rfl hZ_start trivial (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB]; simp [Φ]) fun X _ hsub hXB ↦ ?_).trans
    (by dsimp only [Φ]; nlinarith [harmonic_mono_le (hr_bd Z hZ),
      harmonic_cast_nonneg (c - 1 - (Zᶜ).ncard)])
  have hX_le : ∀ x : Fin n, x.val ≤ m → x ∈ X := fun x hx ↦ hsub (hZ x hx)
  set r := (Xᶜ).ncard; have hr_le : r ≤ c - 1 := hr_bd X hX_le; set k := c - r
  have hr_pos : 1 ≤ r := (Set.ncard_pos (Set.toFinite _)).mpr (by
    by_contra h; exact Set.mem_singleton_iff.not.mp hXB
      (Set.eq_univ_of_forall fun x ↦ by_contra fun hx ↦ h ⟨x, hx⟩))
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  let C : Set (Fin n) := {u : Fin n | m ≤ u.val}
  have hCX_card : (C ∩ X).ncard = k := by
    have hc_eq := Set.ncard_union_eq (s := C ∩ X) (t := Xᶜ)
      (Set.disjoint_left.mpr fun _ hu hu' ↦ hu' hu.2) (Set.toFinite _) (Set.toFinite _)
    rw [show (C ∩ X) ∪ Xᶜ = C by
      ext u; simp only [C, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left fun huX ↦ le_of_lt (not_le.mp fun hle ↦ huX (hX_le u hle)),
        fun hmu ↦ by_cases (fun huX ↦ Or.inl ⟨hmu, huX⟩) Or.inr⟩,
      ncard_fin_ge (by omega : m ≤ n)] at hc_eq; dsimp only [c, r, k] at hc_eq ⊢; omega
  have hgain_lb : ((k : ℝ) * (r : ℝ)) / ((n : ℝ) * (c : ℝ)) ≤ continuousGainProb D X := by
    rw [continuousGainProb_eq_sum_activeOutDegree, Fintype.card_fin]
    have hs : ∑ u : Fin n, ((r : ℝ) / (c : ℝ)) * (C ∩ X).indicator (fun _ ↦ (1 : ℝ)) u ≤
        ∑ u : Fin n, X.indicator (fun u ↦ (activeOutDegree D X u : ℝ) / (D.outDegree u : ℝ)) u :=
      Finset.sum_le_sum fun u _ ↦ by
        by_cases huCX : u ∈ C ∩ X
        · have hact : activeOutDegree D X u = r := by
            rw [activeOutDegree_def]; congr 1; ext z
            simp only [mem_activeOutNeighborSet_iff, Set.mem_compl_iff]
            exact ⟨And.left, fun hzX ↦ ⟨hzX, hcliq u z huCX.1
              (le_of_lt (not_le.mp fun hle ↦ hzX (hX_le z hle))) fun huz ↦ hzX (huz ▸ huCX.2)⟩⟩
          have hd_pos : 0 < D.outDegree u := by have := activeOutDegree_le_outDegree D X u; omega
          rw [Set.indicator_of_mem huCX, Set.indicator_of_mem huCX.2, mul_one, hact]
          exact div_le_div_of_nonneg_left hr_r.le (Nat.cast_pos.mpr hd_pos)
            (by exact_mod_cast hdeg u huCX.1)
        · rw [Set.indicator_of_notMem huCX, mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u
    rw [← Finset.mul_sum, sum_indicator_one_eq_ncard, hCX_card] at hs
    exact (show ((k : ℝ) * (r : ℝ)) / ((n : ℝ) * (c : ℝ)) =
      (n : ℝ)⁻¹ * (((r : ℝ) / (c : ℝ)) * (k : ℝ)) by
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring).trans_le
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have hsum : ∑ w : Fin n, continuousExpandProb D X w * Φ (insert w X) =
      continuousGainProb D X * (Φ X - (n : ℝ) * ((k : ℝ)⁻¹ + (r : ℝ)⁻¹)) := by
    rw [continuousGainProb_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ X
    · simp [continuousExpandProb_of_mem hw]
    · have hr' : ((insert w X)ᶜ).ncard + 1 = r := ncard_compl_insert_add_one hw
      have hhk : (harmonic (c - 1 - ((insert w X)ᶜ).ncard) : ℝ) =
          (harmonic (c - 1 - r) : ℝ) + (k : ℝ)⁻¹ := by
        rw [show c - 1 - ((insert w X)ᶜ).ncard = (c - 1 - r) + 1 by omega, harmonic_cast_succ,
          show (((c - 1 - r) + 1 : ℕ) : ℝ) = (k : ℝ) by exact_mod_cast (by omega)]
      have hhr : (harmonic r : ℝ) = (harmonic (((insert w X)ᶜ).ncard) : ℝ) + (r : ℝ)⁻¹ := by
        conv_lhs => rw [← hr', harmonic_cast_succ, hr']
      dsimp only [Φ]; rw [hhk, hhr]; ring
  have hfac : ((n : ℝ) * ((k : ℝ)⁻¹ + (r : ℝ)⁻¹)) * ((k : ℝ) * (r : ℝ)) = (n : ℝ) * (c : ℝ) := by
    have : (k : ℝ) + (r : ℝ) = (c : ℝ) := by exact_mod_cast (by omega : k + r = c)
    field_simp [hk_r.ne', hr_r.ne']; linarith
  have hnc_pos : (0 : ℝ) < (n : ℝ) * (c : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_pos.mpr (by omega))
  have hmul := (div_le_iff₀ hnc_pos).mp hgain_lb
  rw [← hfac] at hmul
  rw [hsum]; linarith [le_of_mul_le_mul_right (by linarith :
    1 * ((k : ℝ) * (r : ℝ)) ≤ (continuousGainProb D X * ((n : ℝ) * ((k : ℝ)⁻¹ + (r : ℝ)⁻¹))) *
      ((k : ℝ) * (r : ℝ))) (mul_pos hk_r hr_r)]

/-- Coupon-collector lower bound `(n - √n - 1) H_{n - √n - 1}` on `classicColonizationTime D 0`
(`4 ≤ n`) when every arc into `{√n + 1, ..., n - 1}` originates in `{√n, ..., n - 1}` and every
vertex in `{√n, ..., n - 1}` has out-degree at least `n - √n - 1`. -/
theorem classicColonizationTime_ge_of_clique_part {n : ℕ} (hn : 4 ≤ n)
    {D : Digraph (Fin n)} (hstart : IsStartingState D {⟨0, by omega⟩})
    (hadj_gt : ∀ u w : Fin n, Nat.sqrt n < w.val → D.Adj u w → Nat.sqrt n ≤ u.val)
    (hdeg_ge : ∀ u : Fin n, Nat.sqrt n ≤ u.val → n - Nat.sqrt n - 1 ≤ D.outDegree u) :
    ((n - Nat.sqrt n - 1 : ℕ) : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) ≤
      classicColonizationTime D ⟨0, by omega⟩ := by
  classical
  set m := Nat.sqrt n; set d := n - m - 1; have hm_add := sqrt_add_two_le hn
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let v₀ : Fin n := ⟨0, by omega⟩; let S : Set (Fin n) := {w : Fin n | m + 1 ≤ w.val}
  let Ψ : Set (Fin n) → ℝ := fun X ↦ (d : ℝ) * (harmonic ((S \ X).ncard) : ℝ)
  rw [classicColonizationTime_def, classicColonizationTimeFrom_eq_classicHittingTimeFrom]
  have hle := le_classicHittingTimeFrom_of_step (D := D) (B := {Set.univ}) (I := Set.univ)
    (M₀ := {v₀}) (Ψ := Ψ) rfl hstart trivial (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB]; simp [Ψ]) (fun X _ hsub _ ↦ ?_)
  · have hS_card : (S \ {v₀}).ncard = d := by
      rw [show S \ {v₀} = S by ext; simp [S, v₀]]
      have hc := ncard_fin_ge (by omega : m + 1 ≤ n); dsimp only [S, d]; omega
    simpa [Ψ, hS_card] using hle
  · by_cases hr0 : (S \ X).ncard = 0
    · have hins0 : ∀ w : Fin n, (S \ insert w X).ncard = 0 := fun w ↦ Nat.eq_zero_of_le_zero
        ((Set.ncard_le_ncard (show S \ insert w X ⊆ S \ X from
          fun _ hx ↦ ⟨hx.1, fun hxX ↦ hx.2 (Set.mem_insert_of_mem w hxX)⟩)
          (Set.toFinite _)).trans_eq hr0)
      simp [Ψ, hr0, hins0]
    · set r := (S \ X).ncard
      have hr_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hX_pos : (0 : ℝ) < (X.ncard : ℝ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite X)).mpr ⟨v₀, hsub (Set.mem_singleton v₀)⟩)
      have hpt : ∀ w : Fin n, classicExpandProb D X w * (Ψ X - Ψ (insert w X)) ≤
          (r : ℝ)⁻¹ * (S \ X).indicator (fun _ ↦ (1 : ℝ)) w := fun w ↦ by
        by_cases hw : w ∈ S \ X
        · rcases hw with ⟨hwS, hwX⟩
          have hmw : m < w.val := by simp only [S, Set.mem_ofPred_eq] at hwS; omega
          have hs : ∑ u : Fin n,
              {u : Fin n | u ∈ X ∧ D.Adj u w}.indicator (fun u ↦ (D.outDegree u : ℝ)⁻¹) u ≤
                ∑ u : Fin n, (d : ℝ)⁻¹ * X.indicator (fun _ ↦ (1 : ℝ)) u :=
            Finset.sum_le_sum fun u _ ↦ by
              by_cases hu : u ∈ X ∧ D.Adj u w
              · rw [Set.indicator_of_mem (show u ∈ {u | u ∈ X ∧ D.Adj u w} from hu),
                  Set.indicator_of_mem hu.1, mul_one]
                exact inv_anti₀ hd_r (by exact_mod_cast hdeg_ge u (hadj_gt u w hmw hu.2))
              · rw [Set.indicator_of_notMem (show u ∉ {u | u ∈ X ∧ D.Adj u w} from hu)]
                exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
          rw [← Finset.mul_sum, sum_indicator_one_eq_ncard] at hs
          have hexp_ub : classicExpandProb D X w ≤ (d : ℝ)⁻¹ := by
            rw [classicExpandProb_of_notMem hwX, inMutantWeight_def]
            exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)
          have hr_eq : (S \ insert w X).ncard + 1 = (S \ X).ncard := by
            have hc := Set.ncard_insert_of_notMem (a := w) (s := S \ insert w X)
              (by simp) (Set.toFinite _)
            rw [show insert w (S \ insert w X) = S \ X by
              ext; simp only [Set.mem_insert_iff, Set.mem_sdiff]; grind] at hc; exact hc.symm
          have hhr : Ψ X - Ψ (insert w X) = (d : ℝ) * (r : ℝ)⁻¹ := by
            dsimp only [Ψ]; conv_lhs => rw [← hr_eq, harmonic_cast_succ, hr_eq]
            ring
          rw [hhr, Set.indicator_of_mem (show w ∈ S \ X from ⟨hwS, hwX⟩), mul_one]
          exact (mul_le_mul_of_nonneg_right hexp_ub (by positivity)).trans_eq (by field_simp)
        · rw [Set.indicator_of_notMem hw]; dsimp only [Ψ]
          rw [show S \ insert w X = S \ X by
            ext; simp only [Set.mem_sdiff, Set.mem_insert_iff]; grind]; simp
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← classicGainProb_def,
        ← Finset.mul_sum, sum_indicator_one_eq_ncard] at hsum
      linarith [inv_mul_cancel₀ hr_r.ne']

/-- Two-phase upper bound decomposing `classicColonizationTime D 0` (`4 ≤ n`) into classic hitting
time to `{X | ∀ x, x ≤ √n → x ∈ X}` plus `2 n H_{n - √n - 1}` when `{√n, ..., n - 1}` is a clique
of out-degree at most `n - √n`. -/
theorem classicColonizationTime_le_classicHittingTimeFrom_prefix_add {n : ℕ} (hn : 4 ≤ n)
    {D : Digraph (Fin n)} (hstart : IsStartingState D {⟨0, by omega⟩})
    (hcliq : ∀ u w : Fin n, Nat.sqrt n ≤ u.val → Nat.sqrt n ≤ w.val → u ≠ w → D.Adj u w)
    (hdeg : ∀ u : Fin n, Nat.sqrt n ≤ u.val → D.outDegree u ≤ n - Nat.sqrt n) :
    classicColonizationTime D ⟨0, by omega⟩ ≤
      classicHittingTimeFrom D {X | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X}
        {⟨0, by omega⟩} +
        2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) := by
  rw [classicColonizationTime_def, classicColonizationTimeFrom_eq_classicHittingTimeFrom]
  exact classicHittingTimeFrom_le_classicHittingTimeFrom_add
    (B₁ := {X | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X}) (B₂ := {Set.univ})
    (C := 2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ))
    (fun _ _ ↦ trivial) rfl (fun X Y hX hXY x hx ↦ hXY (hX x hx)) hstart
    (mul_nonneg (by positivity) (harmonic_cast_nonneg _)) fun Z hZ _ ↦ by
      rw [← classicColonizationTimeFrom_eq_classicHittingTimeFrom]
      exact (classicColonizationTimeFrom_le_colonizationTimeFrom _ Z).trans
        (colonizationTimeFrom_le_of_clique_part hn hcliq hdeg hZ)

/-- The lollipop clique coupon-collector scale `(n - √n - 1) H_{n - √n - 1}` (`n = k + 4`) has
asymptotic order `Θ(n log n)`. -/
theorem isTheta_lollipopCliqueHarmonic :
    (fun k : ℕ ↦ ((k + 4 - Nat.sqrt (k + 4) - 1 : ℕ) : ℝ) *
      (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) =Θ[atTop]
      (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine isTheta_of_eventually_bounds (c₁ := 1 / 4) (c₂ := 1 + (Real.log 2)⁻¹) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 12] with k hk
  set N := k + 4; set m := Nat.sqrt N; set s := Real.sqrt (N : ℝ)
  have hN4 : 4 ≤ N := by omega
  have hs4 : 4 ≤ s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 16 ≤ N))
  have hsq : s ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hm_s : (m : ℝ) ≤ s := (sqrt_real_bounds hN4).2
  have hm_add : m + 2 ≤ N := sqrt_add_two_le hN4
  have hd_half : (1 / 2 : ℝ) * (N : ℝ) ≤ ((N - m - 1 : ℕ) : ℝ) := by
    have hc := Nat.cast_sub (R := ℝ) (by omega : m + 1 ≤ N); push_cast at hc
    rw [show N - m - 1 = N - (m + 1) by omega, hc, ← hsq]; nlinarith
  have hd_le : ((N - m - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - m - 1 ≤ N)
  have hharm_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ (harmonic (N - m - 1) : ℝ) := by
    have h1 := log_add_one_le_harmonic (N - m - 1)
    rw [show N - m - 1 + 1 = N - m by omega] at h1
    have h2 : Real.log s ≤ Real.log ((N - m : ℕ) : ℝ) := Real.log_le_log (by linarith)
      (by rw [Nat.cast_sub (R := ℝ) (by omega : m ≤ N), ← hsq]; nlinarith)
    have hls : Real.log (N : ℝ) = 2 * Real.log s := by rw [← hsq, Real.log_pow]; push_cast; ring
    linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (N : ℝ) :=
    (one_le_inv_mul₀ hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ N)))
  have hharm_hi : (harmonic (N - m - 1) : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Real.log (N : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hd_le
    linarith [harmonic_le_one_add_log (N - m - 1)]
  have hharm_nn : (0 : ℝ) ≤ (harmonic (N - m - 1) : ℝ) := harmonic_cast_nonneg _
  exact ⟨by positivity, by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity], by
    nlinarith [mul_le_mul hd_le hharm_hi hharm_nn (by positivity : (0 : ℝ) ≤ (N : ℝ))]⟩

/-- The lollipop classic-Moran upper-bound expression `2 n + 2 n H_{n - √n - 1}` (`n = k + 4`) is
`O(n log n)`. -/
theorem isBigO_lollipopCliqueUpper :
    (fun k : ℕ ↦ 2 * ((k + 4 : ℕ) : ℝ) +
      2 * ((k + 4 : ℕ) : ℝ) * (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (2 + 4 * (Real.log 2)⁻¹) ?_
  filter_upwards [eventually_ge_atTop 12] with k hk
  set N := k + 4; set m := Nat.sqrt N
  have hm_add : m + 2 ≤ N := sqrt_add_two_le (by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (N : ℝ) :=
    (one_le_inv_mul₀ hlog2).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ N)))
  have hharm_hi : (harmonic (N - m - 1) : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Real.log (N : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (by omega : N - m - 1 ≤ N) : ((N - m - 1 : ℕ) : ℝ) ≤ (N : ℝ))
    linarith [harmonic_le_one_add_log (N - m - 1)]
  have hharm_nn : (0 : ℝ) ≤ (harmonic (N - m - 1) : ℝ) := harmonic_cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h1_le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
    mul_le_mul_of_nonneg_left hharm_hi (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]

end PrefixAndCliqueBounds

section LollipopGraph

/-- Undirected lollipop graph `L_n` on `Fin n` (Definition 13, `arxiv.tex:L1075-1084`), consisting
under `0`-indexing (`i = v - 1`) of the path `{0, ..., √n - 1}` joined by bridge edge
`(√n - 1, √n)` to the clique `{√n, ..., n - 1}`. -/
def lollipopGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨ (j.val + 1 = i.val ∧ j.val < Nat.sqrt n) ∨
    (i ≠ j ∧ Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨hne, hi, hj⟩
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr ⟨hne.symm, hj, hi⟩)]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- Definitional formula for `(lollipopGraph n).Adj`. -/
lemma lollipopGraph_def (n : ℕ) : (lollipopGraph n).Adj = fun i j ↦
    (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨ (j.val + 1 = i.val ∧ j.val < Nat.sqrt n) ∨
      (i ≠ j ∧ Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val) := by rfl

/-- Adjacency characterization in `lollipopGraph n`. -/
@[simp] theorem lollipopGraph_adj {n : ℕ} {i j : Fin n} : (lollipopGraph n).Adj i j ↔
    (i.val + 1 = j.val ∧ i.val < Nat.sqrt n) ∨ (j.val + 1 = i.val ∧ j.val < Nat.sqrt n) ∨
      (i ≠ j ∧ Nat.sqrt n ≤ i.val ∧ Nat.sqrt n ≤ j.val) := by rw [lollipopGraph_def]

/-- Decidable adjacency instance for `lollipopGraph n`. -/
instance instDecidableRelLollipopGraphAdj (n : ℕ) : DecidableRel (lollipopGraph n).Adj :=
  fun i j ↦ decidable_of_iff _ (lollipopGraph_adj (i := i) (j := j)).symm

private lemma lollipop_outDegree_eq_degree (n : ℕ) (u : Fin n) :
    (lollipopGraph n).toDigraph.outDegree u = (lollipopGraph n).degree u := by
  rw [Digraph.outDegree_eq_ncard]; exact (lollipopGraph n).ncard_neighborSet u

/-- Every nonempty lollipop graph `lollipopGraph n` (`0 < n`) is connected. -/
theorem connected_lollipopGraph {n : ℕ} (hn : 0 < n) : (lollipopGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : ∀ w : Fin n, (lollipopGraph n).Reachable ⟨0, hn⟩ w := fun w ↦ by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
    · subst h1; rw [Subsingleton.elim w ⟨0, hn⟩]
    · have hm_lt := sqrt_lt_self hn2
      have hpath : ∀ k (hk : k ≤ Nat.sqrt n),
          (lollipopGraph n).Reachable ⟨0, hn⟩ ⟨k, lt_of_le_of_lt hk hm_lt⟩ := fun k hk ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          exact (ih (by omega)).trans
            (lollipopGraph_adj.mpr (Or.inl ⟨rfl, Nat.lt_of_succ_le hk⟩)).reachable
      exact if hwm : w.val ≤ Nat.sqrt n then hpath w.val hwm
        else (hpath (Nat.sqrt n) le_rfl).trans (lollipopGraph_adj.mpr (Or.inr (Or.inr
          ⟨fun h ↦ (not_le.mp hwm).ne (congrArg Fin.val h), le_rfl,
            (not_le.mp hwm).le⟩))).reachable
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- In `lollipopGraph n` (`4 ≤ n`), endpoint vertex `0` has degree `1`. -/
theorem degree_lollipopGraph_zero {n : ℕ} (hn : 4 ≤ n) :
    (lollipopGraph n).degree ⟨0, by omega⟩ = 1 := by
  have hm := two_le_sqrt hn
  rw [← (lollipopGraph n).ncard_neighborSet ⟨0, by omega⟩, show (lollipopGraph n).neighborSet
    ⟨0, by omega⟩ = {⟨1, by omega⟩} by ext; simp [SimpleGraph.mem_neighborSet, Fin.ext_iff]; omega,
    Set.ncard_singleton]

/-- In `lollipopGraph n` (`4 ≤ n`), every interior path vertex `1 ≤ u < √n` has degree `2`. -/
theorem degree_lollipopGraph_of_lt_sqrt {n : ℕ} (hn : 4 ≤ n) {u : Fin n}
    (hu1 : 1 ≤ u.val) (hum : u.val < Nat.sqrt n) : (lollipopGraph n).degree u = 2 := by
  have hm_add := sqrt_add_two_le hn
  let uPrev : Fin n := ⟨u.val - 1, by omega⟩; let uNext : Fin n := ⟨u.val + 1, by omega⟩
  rw [← (lollipopGraph n).ncard_neighborSet u, show (lollipopGraph n).neighborSet u =
    {uPrev, uNext} by ext; simp [SimpleGraph.mem_neighborSet, Fin.ext_iff, uPrev, uNext]; omega,
    Set.ncard_pair (by simp [uPrev, uNext, Fin.ext_iff])]

/-- In `lollipopGraph n` (`4 ≤ n`), the bridge-clique vertex `√n` has degree `n - √n`. -/
theorem degree_lollipopGraph_sqrt {n : ℕ} (hn : 4 ≤ n) :
    (lollipopGraph n).degree ⟨Nat.sqrt n, by nlinarith [Nat.sqrt_le n]⟩ = n - Nat.sqrt n := by
  set m := Nat.sqrt n; have hm2 := two_le_sqrt hn
  let vm : Fin n := ⟨m, by nlinarith [Nat.sqrt_le n]⟩
  rw [← (lollipopGraph n).ncard_neighborSet vm, show (lollipopGraph n).neighborSet vm =
    {w : Fin n | m - 1 ≤ w.val ∧ w ≠ vm} by
      ext; simp [SimpleGraph.mem_neighborSet, Fin.ext_iff, vm]; omega,
    ncard_fin_ge_ne (by dsimp only [vm]; omega)]; omega

/-- In `lollipopGraph n`, every non-bridge clique vertex `u > √n` has degree `n - √n - 1`. -/
theorem degree_lollipopGraph_of_sqrt_lt {n : ℕ} {u : Fin n} (hum : Nat.sqrt n < u.val) :
    (lollipopGraph n).degree u = n - Nat.sqrt n - 1 := by
  have hnb : (lollipopGraph n).neighborSet u = {w : Fin n | Nat.sqrt n ≤ w.val ∧ w ≠ u} := by
    ext w; simp only [SimpleGraph.mem_neighborSet, lollipopGraph_adj, Set.mem_ofPred_eq]
    refine ⟨?_, fun ⟨hmw, hne⟩ ↦ Or.inr (Or.inr ⟨hne.symm, hum.le, hmw⟩)⟩
    rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨hne, _, hmw⟩) <;> [omega; omega; exact ⟨hmw, hne.symm⟩]
  rw [← (lollipopGraph n).ncard_neighborSet u, hnb, ncard_fin_ge_ne hum.le]

private lemma lollipop_outDegree_le_clique {n : ℕ} (hn : 4 ≤ n) {u : Fin n}
    (hmu : Nat.sqrt n ≤ u.val) : (lollipopGraph n).toDigraph.outDegree u ≤ n - Nat.sqrt n := by
  rw [lollipop_outDegree_eq_degree]
  rcases eq_or_lt_of_le hmu with h_eq | h_lt
  · rw [show u = ⟨Nat.sqrt n, by nlinarith [Nat.sqrt_le n]⟩ from Fin.ext h_eq.symm,
      degree_lollipopGraph_sqrt hn]
  · rw [degree_lollipopGraph_of_sqrt_lt h_lt]; omega

end LollipopGraph

section TimeSeparation

private lemma lollipop_forward_uniq {n : ℕ} (u w : Fin n) (hu : u.val < Nat.sqrt n)
    (huw : u.val < w.val) (hadj : (lollipopGraph n).toDigraph.Adj u w) : w.val = u.val + 1 := by
  rw [SimpleGraph.toDigraph_adj, lollipopGraph_adj] at hadj
  rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma lollipop_path_outDegree_cast {n : ℕ} (hn : 4 ≤ n) (j : Fin (Nat.sqrt n)) :
    ((lollipopGraph n).toDigraph.outDegree
      ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩ : ℝ) =
      2 - if j = ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt hn)⟩ then 1 else 0 := by
  rw [lollipop_outDegree_eq_degree]
  rcases eq_or_ne j ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt hn)⟩ with rfl | hj0
  · simp [degree_lollipopGraph_zero hn]; norm_num
  · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0)
    simp [hj0, degree_lollipopGraph_of_lt_sqrt
      (u := ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩) hn hj1 j.isLt]

/-- Exact expected continuous Moran time `(2 √n - 1) n` from `{0}` until `{0, ..., √n}` are
colonized on `lollipopGraph n` (`4 ≤ n`). -/
theorem hittingTimeFrom_lollipopGraph_prefix {n : ℕ} (hn : 4 ≤ n) :
    hittingTimeFrom (lollipopGraph n).toDigraph
      {X : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X} {⟨0, by omega⟩} =
      (2 * (Nat.sqrt n : ℝ) - 1) * (n : ℝ) := by
  rw [prefix_chain_eq hn (lollipopGraph n).toDigraph (c := fun _ ↦ (n : ℝ))
    (continuousGainProb_def _) (fun _ _ hw ↦ continuousExpandProb_of_mem hw)
    (fun _ _ _ hw ↦ by rw [continuousExpandProb_of_notMem hw, Fintype.card_fin])
    (fun _ _ ↦ by positivity) (hittingTimeFrom_eq_zero_of_mem fun _ hx ↦ hx)
    (fun _ _ hnotB ↦ hittingTimeFrom_jump_eq (fun _ _ ↦ trivial)
      (isStartingState_toDigraph_of_connected (connected_lollipopGraph (by omega))
        ⟨⟨0, by omega⟩, by simp⟩) hnotB)
    (fun _ hj ↦ lollipopGraph_adj.mpr (Or.inl ⟨rfl, hj⟩)) lollipop_forward_uniq]
  simp_rw [lollipop_path_outDegree_cast hn, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Two-sided bounds on expected continuous Moran colonization time of `lollipopGraph n` starting
from `0` (`4 ≤ n`). -/
theorem colonizationTime_lollipopGraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    (2 * (Nat.sqrt n : ℝ) - 1) * (n : ℝ) ≤
        colonizationTime (lollipopGraph n).toDigraph ⟨0, by omega⟩ ∧
      colonizationTime (lollipopGraph n).toDigraph ⟨0, by omega⟩ ≤
        (2 * (Nat.sqrt n : ℝ) - 1) * (n : ℝ) +
          2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) := by
  have hstart : IsStartingState (lollipopGraph n).toDigraph {⟨0, by omega⟩} :=
    isStartingState_toDigraph_of_connected (connected_lollipopGraph (by omega)) ⟨_, rfl⟩
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom,
    ← hittingTimeFrom_lollipopGraph_prefix hn]
  refine ⟨hittingTimeFrom_mono_target
      (fun X hX ↦ by rw [Set.mem_singleton_iff.mp hX]; exact fun _ _ ↦ trivial) hstart rfl,
    hittingTimeFrom_le_hittingTimeFrom_add
      (B₁ := {X | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X}) (B₂ := {Set.univ})
      (fun _ _ ↦ trivial) rfl (fun X Y hX hXY x hx ↦ hXY (hX x hx)) hstart
      (mul_nonneg (by positivity) (harmonic_cast_nonneg _)) fun Z hZ _ ↦ ?_⟩
  rw [← colonizationTimeFrom_eq_hittingTimeFrom]
  exact colonizationTimeFrom_le_of_clique_part hn
    (fun _ _ hmu hmw hne ↦ lollipopGraph_adj.mpr (Or.inr (Or.inr ⟨hne, hmu, hmw⟩)))
    (fun _ hmu ↦ lollipop_outDegree_le_clique hn hmu) hZ

/-- Expected continuous Moran colonization time on `lollipopGraph (n + 4)` from vertex `0` grows as
`Θ((n + 4) √(n + 4))` (`\label{different times}`, Theorem 11, `arxiv.tex:L1091-1093`). -/
theorem isTheta_colonizationTime_lollipopGraph :
    (fun n : ℕ ↦ colonizationTime (lollipopGraph (n + 4)).toDigraph ⟨0, by omega⟩) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) * Real.sqrt ((n + 4 : ℕ) : ℝ)) := by
  refine isTheta_of_eventually_bounds (c₁ := 1 / 2) (c₂ := 6) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 0] with k _
  set N := k + 4; have hN4 : 4 ≤ N := by omega
  have hm_add : Nat.sqrt N + 2 ≤ N := sqrt_add_two_le hN4
  have hm2 : (2 : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast two_le_sqrt hN4
  obtain ⟨hms_lo, hms_hi⟩ := sqrt_real_bounds hN4
  obtain ⟨hT_lo, hT_hi⟩ := colonizationTime_lollipopGraph_bounds hN4
  have hharm := harmonic_le_two_sqrt (n := N) (k := N - Nat.sqrt N - 1) (by omega) (by omega)
  exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg (N : ℝ)],
    by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]⟩

/-- Expected continuous-clock real colonization time on `lollipopGraph (n + 4)` from vertex `0`
grows as `Θ(√(n + 4))`. -/
theorem isTheta_realTime_lollipopGraph :
    (fun n : ℕ ↦ realTime (lollipopGraph (n + 4)).toDigraph ⟨0, by omega⟩) =Θ[atTop]
      (fun n : ℕ ↦ Real.sqrt ((n + 4 : ℕ) : ℝ)) := by
  have hrel : ∀ k : ℕ, colonizationTime (lollipopGraph (k + 4)).toDigraph ⟨0, by omega⟩ =
      ((k + 4 : ℕ) : ℝ) * realTime (lollipopGraph (k + 4)).toDigraph ⟨0, by omega⟩ := fun k ↦ by
    simpa [Fintype.card_fin] using colonizationTime_eq_card_mul_realTime
      (isStartingState_toDigraph_of_connected
        (connected_lollipopGraph (n := k + 4) (by omega)) ⟨_, rfl⟩)
  have cancel : ∀ {f g : ℕ → ℝ}, (fun k ↦ ((k + 4 : ℕ) : ℝ) * f k) =O[atTop]
      (fun k ↦ ((k + 4 : ℕ) : ℝ) * g k) → f =O[atTop] g := fun h ↦ by
    obtain ⟨c, _, hc⟩ := h.exists_pos; rw [isBigOWith_iff] at hc
    refine IsBigO.of_bound c (hc.mono fun k hk ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k + 4 : ℕ))] at hk
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (k + 4 : ℕ))
  obtain ⟨hO, hΩ⟩ := isTheta_colonizationTime_lollipopGraph
  simp_rw [hrel] at hO hΩ; exact ⟨cancel hO, cancel hΩ⟩

/-- Exact expected classic Moran time `(√n)(√n + 1) - 1` from `{0}` until `{0, ..., √n}` are
colonized on `lollipopGraph n` (`4 ≤ n`). -/
theorem classicHittingTimeFrom_lollipopGraph_prefix {n : ℕ} (hn : 4 ≤ n) :
    classicHittingTimeFrom (lollipopGraph n).toDigraph
      {X : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X} {⟨0, by omega⟩} =
      (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) + 1) - 1 := by
  let j0 : Fin (Nat.sqrt n) := ⟨0, lt_of_lt_of_le zero_lt_two (two_le_sqrt hn)⟩
  rw [classicHittingTimeFrom_prefix_eq_sum hn (lollipopGraph n).toDigraph
    (isStartingState_toDigraph_of_connected (connected_lollipopGraph (by omega)) ⟨_, rfl⟩)
    (fun _ hj ↦ lollipopGraph_adj.mpr (Or.inl ⟨rfl, hj⟩)) lollipop_forward_uniq]
  have hterm : ∀ j : Fin (Nat.sqrt n), ((j.val + 1 : ℕ) : ℝ) *
      ((lollipopGraph n).toDigraph.outDegree
        ⟨j.val, lt_trans j.isLt (by nlinarith [Nat.sqrt_le n])⟩ : ℝ) =
      2 * ((j.val + 1 : ℕ) : ℝ) - if j = j0 then 1 else 0 := fun j ↦ by
    rw [lollipop_path_outDegree_cast hn j, mul_sub]
    rcases eq_or_ne j j0 with rfl | hj
    · simp [j0]
    · simp [j0] at hj; simp [j0, hj]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ ((j + 1 : ℕ) : ℝ)), sum_range_add_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Two-sided bounds on expected classic Moran colonization time of `lollipopGraph n` starting from
`0` (`4 ≤ n`). -/
theorem classicColonizationTime_lollipopGraph_bounds {n : ℕ} (hn : 4 ≤ n) :
    ((n - Nat.sqrt n - 1 : ℕ) : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) ≤
        classicColonizationTime (lollipopGraph n).toDigraph ⟨0, by omega⟩ ∧
      classicColonizationTime (lollipopGraph n).toDigraph ⟨0, by omega⟩ ≤
        2 * (n : ℝ) + 2 * (n : ℝ) * (harmonic (n - Nat.sqrt n - 1) : ℝ) := by
  have hstart : IsStartingState (lollipopGraph n).toDigraph {⟨0, by omega⟩} :=
    isStartingState_toDigraph_of_connected (connected_lollipopGraph (by omega)) ⟨_, rfl⟩
  refine ⟨classicColonizationTime_ge_of_clique_part hn hstart
    (fun _ _ _ hadj ↦ by
      rw [SimpleGraph.toDigraph_adj, lollipopGraph_adj] at hadj
      rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hmu, _⟩ <;> omega)
    (fun u hmu ↦ by
      rw [lollipop_outDegree_eq_degree]; rcases eq_or_lt_of_le hmu with h_eq | h_lt
      · rw [show u = ⟨Nat.sqrt n, by nlinarith [Nat.sqrt_le n]⟩ from Fin.ext h_eq.symm,
          degree_lollipopGraph_sqrt hn]; omega
      · rw [degree_lollipopGraph_of_sqrt_lt h_lt]),
    (classicColonizationTime_le_classicHittingTimeFrom_prefix_add hn hstart
      (fun _ _ hmu hmw hne ↦ lollipopGraph_adj.mpr (Or.inr (Or.inr ⟨hne, hmu, hmw⟩)))
      (fun _ hmu ↦ lollipop_outDegree_le_clique hn hmu)).trans ?_⟩
  rw [classicHittingTimeFrom_lollipopGraph_prefix hn]
  linarith [show (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sqrt_le n,
    show (Nat.sqrt n : ℝ) ≤ (n : ℝ) by exact_mod_cast (sqrt_lt_self (by omega)).le]

/-- Expected classic Moran colonization time on `lollipopGraph (n + 4)` from vertex `0` grows as
`Θ((n + 4) log(n + 4))` (`\label{different times}`, Theorem 11, `arxiv.tex:L1091-1093`). -/
theorem isTheta_classicColonizationTime_lollipopGraph :
    (fun n : ℕ ↦ classicColonizationTime (lollipopGraph (n + 4)).toDigraph ⟨0, by omega⟩) =Θ[atTop]
      (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ) * Real.log ((n + 4 : ℕ) : ℝ)) := by
  have hlo : (fun k : ℕ ↦ ((k + 4 - Nat.sqrt (k + 4) - 1 : ℕ) : ℝ) *
      (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ classicColonizationTime (lollipopGraph (k + 4)).toDigraph ⟨0, by omega⟩) :=
    IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ by
      have hbd := (classicColonizationTime_lollipopGraph_bounds (n := k + 4) (by omega)).1
      have hnn : 0 ≤ ((k + 4 - Nat.sqrt (k + 4) - 1 : ℕ) : ℝ) *
          (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ) :=
        mul_nonneg (by positivity) (harmonic_cast_nonneg _)
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hbd), one_mul]
      exact hbd
  have hhi : (fun k : ℕ ↦ classicColonizationTime (lollipopGraph (k + 4)).toDigraph
      ⟨0, by omega⟩) =O[atTop]
      (fun k : ℕ ↦ 2 * ((k + 4 : ℕ) : ℝ) +
        2 * ((k + 4 : ℕ) : ℝ) * (harmonic (k + 4 - Nat.sqrt (k + 4) - 1) : ℝ)) :=
    IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ by
      obtain ⟨h1, h2⟩ := classicColonizationTime_lollipopGraph_bounds (n := k + 4) (by omega)
      have hnn : 0 ≤ classicColonizationTime (lollipopGraph (k + 4)).toDigraph ⟨0, by omega⟩ :=
        (mul_nonneg (by positivity) (harmonic_cast_nonneg _)).trans h1
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans h2), one_mul]
      exact h2
  exact ⟨hhi.trans isBigO_lollipopCliqueUpper,
    isTheta_lollipopCliqueHarmonic.symm.isBigO.trans hlo⟩

/-- Connected simple graphs `G_n` (`n = k + 4`) with initial vertices `v_n` whose continuous Moran
colonization time grows as `Θ(n √n)` whereas classic Moran colonization time grows as
`Θ(n log n)` (`\label{different times}`, Theorem 11, `arxiv.tex:L1091-1093`). -/
theorem exists_simpleGraph_colonizationTime_separation :
    ∃ (G : ∀ k : ℕ, SimpleGraph (Fin (k + 4))) (v : ∀ k : ℕ, Fin (k + 4)),
      (∀ k : ℕ, (G k).Connected) ∧
        ((fun k : ℕ ↦ colonizationTime (G k).toDigraph (v k)) =Θ[atTop]
          (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.sqrt ((k + 4 : ℕ) : ℝ))) ∧
        ((fun k : ℕ ↦ classicColonizationTime (G k).toDigraph (v k)) =Θ[atTop]
          (fun k : ℕ ↦ ((k + 4 : ℕ) : ℝ) * Real.log ((k + 4 : ℕ) : ℝ))) :=
  ⟨fun k ↦ lollipopGraph (k + 4), fun _ ↦ ⟨0, by omega⟩,
    fun _ ↦ connected_lollipopGraph (by omega),
    isTheta_colonizationTime_lollipopGraph, isTheta_classicColonizationTime_lollipopGraph⟩

/-- Witness on `L_{16}` (`√16 = 4`) for `arxiv.tex:L1115` (proof of `\label{different times}`)
that the true classic hitting time along the path prefix is `1 + ∑_{i=2}^4 2i = 19`, differing
from the sign-flipped formula `√n(√n - 1) - 1 = 11` in the source proof. -/
theorem errata_lollipopGraph_prefix_ne_source_formula :
    let n : ℕ := 16
    classicHittingTimeFrom (lollipopGraph n).toDigraph
      {X : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X} {⟨0, by decide⟩} = 19 ∧
      (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) - 1) - 1 = 11 ∧
      classicHittingTimeFrom (lollipopGraph n).toDigraph
        {X : Set (Fin n) | ∀ x : Fin n, x.val ≤ Nat.sqrt n → x ∈ X} {⟨0, by decide⟩} ≠
        (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) - 1) - 1 := by
  intro n
  have h16 := classicHittingTimeFrom_lollipopGraph_prefix (n := 16) (by decide)
  have hsqrt_nat : Nat.sqrt 16 = 4 := by
    have hlo : 4 ≤ Nat.sqrt 16 := Nat.le_sqrt.mpr (by decide)
    have hsq := Nat.sqrt_le 16
    nlinarith
  have hsqrt : (Nat.sqrt 16 : ℝ) = 4 := by exact_mod_cast hsqrt_nat
  dsimp only [n] at h16 ⊢
  rw [hsqrt] at h16 ⊢
  refine ⟨by linarith, by norm_num, ?_⟩
  linarith

end TimeSeparation

end Papers.arxiv_2410_09476
