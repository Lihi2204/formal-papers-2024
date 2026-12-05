module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2405_18177.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2405_18177.Preliminaries
import Papers.arxiv_2405_18177.SpectralInertia

/-!
# Resistance Energy, Basic Bounds, and Standard Graph Families

Formalizes the resistance energy identity `E_R(G) = 2 ρ_1(G)`, its spectral and Kirchhoff-index
lower bounds, the repair and counterexample for the Remark on Kirchhoff indices, and the exact
resistance energies of `K_n`, `C_n`, and `K_{n,n}` from Section 4 (*Resistance Energy*) of
Haritha T and Chithra A, "On the resistance regular graphs" (`arXiv:2405.18177`).

## Main declarations

- **Energy identity and basic bounds**: `resEnergy_eq_two_mul_resSpectralRadius`,
  `two_mul_sqrt_mean_sq_resDegree_le_resEnergy`, `two_mul_sqrt_mean_sq_resDegree_eq_resEnergy_iff`,
  `four_mul_kirchhoffIndex_div_card_le_resEnergy`,
  `four_mul_kirchhoffIndex_div_card_eq_resEnergy_iff`, `IsResRegularOf.resEnergy_eq`,
  `kirchhoffIndex_eq_of_isResRegularOf`.
- **Standard graph families**: `resDist_top_of_ne`, `isResRegularOf_top`,
  `resEnergy_completeGraph`, `isResRegularOf_cycleGraph`, `exists_isResRegular_kirchhoffIndex_ne`,
  `resEnergy_cycleGraph`, `resEnergy_completeBipartite_self`.

## Source correspondence

- `resreg.tex:369`: `resEnergy_eq_two_mul_resSpectralRadius`.
- `resreg.tex:371-376`: `two_mul_sqrt_mean_sq_resDegree_le_resEnergy`,
  `two_mul_sqrt_mean_sq_resDegree_eq_resEnergy_iff`.
- `resreg.tex:378-380`: `four_mul_kirchhoffIndex_div_card_le_resEnergy`,
  `four_mul_kirchhoffIndex_div_card_eq_resEnergy_iff`.
- `resreg.tex:382-386` (`\label{cor7.3.1}`): `IsResRegularOf.resEnergy_eq`.
- `resreg.tex:387-389` (Remark, repair & counterexample): `kirchhoffIndex_eq_of_isResRegularOf`,
  `exists_isResRegular_kirchhoffIndex_ne`.
- `resreg.tex:391-455`: `resDist_top_of_ne`, `isResRegularOf_top`, `resEnergy_completeGraph`,
  `isResRegularOf_cycleGraph`, `resEnergy_cycleGraph`, `resEnergy_completeBipartite_self`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section EnergyAndBasicBounds

/-- **Energy identity (`resreg.tex:369`)**: for every finite connected graph `G`,
`E_R(G) = 2 * ρ_1(G)`. -/
theorem resEnergy_eq_two_mul_resSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resEnergy G = 2 * resSpectralRadius G := by
  have : Nonempty V := hG.nonempty
  by_cases hN : Nontrivial V
  · set k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    have h0_pos : 0 < resEigenvalues G k0 := resEigenvalues_zero_pos hG
    have hsum0 : resEigenvalues G k0 + ∑ k ∈ Finset.univ.erase k0, resEigenvalues G k = 0 := by
      rw [Finset.add_sum_erase Finset.univ (resEigenvalues G) (Finset.mem_univ k0)]
      exact sum_resEigenvalues_eq_zero G
    have hk0_eq : resEigenvalues G k0 = resSpectralRadius G :=
      (resSpectralRadius_eq_resEigenvalues_zero G).symm
    have herase : ∑ k ∈ Finset.univ.erase k0, |resEigenvalues G k| = resSpectralRadius G := by
      have hneg : ∀ k ∈ Finset.univ.erase k0, |resEigenvalues G k| = -resEigenvalues G k :=
        fun k hk ↦ abs_of_neg (resEigenvalues_neg_of_ne_zero hG (Finset.ne_of_mem_erase hk))
      rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
      linarith
    rw [resEnergy_def, ← Finset.add_sum_erase Finset.univ (fun k ↦ |resEigenvalues G k|)
      (Finset.mem_univ k0), abs_of_pos h0_pos, hk0_eq, herase, two_mul]
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hN
    have hcard : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V,
      fun x ↦ Subsingleton.elim x _⟩
    set k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    have hsubFin : Subsingleton (Fin (Fintype.card V)) :=
      ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    have h0 : resEigenvalues G k0 = 0 := by
      have hs := sum_resEigenvalues_eq_zero G
      rwa [Finset.sum_eq_single k0 (fun k _ hk ↦ absurd (Subsingleton.elim k k0) hk)
        (fun h ↦ absurd (Finset.mem_univ k0) h)] at hs
    have hrad : resSpectralRadius G = 0 := by
      rw [resSpectralRadius_eq_resEigenvalues_zero, h0]
    rw [resEnergy_def, Finset.sum_eq_single k0
      (fun k _ hk ↦ absurd (Subsingleton.elim k k0) hk)
      (fun h ↦ absurd (Finset.mem_univ k0) h), h0, hrad, abs_zero, mul_zero]

/-- **Proposition (`resreg.tex:371-376`, inequality)**: for connected `G` on `n ≥ 2` vertices,
`2 * √((∑ i, R_i^2) / n) ≤ E_R(G)`. -/
theorem two_mul_sqrt_mean_sq_resDegree_le_resEnergy {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) ≤ resEnergy G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG]
  exact mul_le_mul_of_nonneg_left (sqrt_mean_sq_resDegree_le_resSpectralRadius hG) (by norm_num)

/-- **Proposition (`resreg.tex:371-376`, equality)**:
`2 * √((∑ i, R_i^2) / n) = E_R(G)` iff `G` is resistance regular. -/
theorem two_mul_sqrt_mean_sq_resDegree_eq_resEnergy_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    2 * Real.sqrt ((∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ)) = resEnergy G ↔
      IsResRegular G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG, mul_right_inj' (by norm_num),
    sqrt_mean_sq_resDegree_eq_resSpectralRadius_iff hG]

/-- **Proposition (`resreg.tex:378-380`, inequality)**: for connected `G` on `n ≥ 2` vertices,
`4 * Kf(G) / n ≤ E_R(G)`. -/
theorem four_mul_kirchhoffIndex_div_card_le_resEnergy {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    4 * kirchhoffIndex G / (Fintype.card V : ℝ) ≤ resEnergy G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG,
    show 4 * kirchhoffIndex G / (Fintype.card V : ℝ) =
      2 * (2 * kirchhoffIndex G / (Fintype.card V : ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left two_mul_kirchhoffIndex_div_card_le_resSpectralRadius
    (by norm_num)

/-- **Proposition (`resreg.tex:378-380`, equality)**:
`4 * Kf(G) / n = E_R(G)` iff `G` is resistance regular. -/
theorem four_mul_kirchhoffIndex_div_card_eq_resEnergy_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    4 * kirchhoffIndex G / (Fintype.card V : ℝ) = resEnergy G ↔ IsResRegular G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG,
    show 4 * kirchhoffIndex G / (Fintype.card V : ℝ) =
      2 * (2 * kirchhoffIndex G / (Fintype.card V : ℝ)) by ring,
    mul_right_inj' (by norm_num), two_mul_kirchhoffIndex_div_card_eq_resSpectralRadius_iff]

/-- **Corollary `cor7.3.1` (`resreg.tex:382-386`)**: if connected `G` is `k`-resistance regular,
then `E_R(G) = 2 * k`. -/
theorem IsResRegularOf.resEnergy_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hk : IsResRegularOf G k) :
    resEnergy G = 2 * k := by
  have : Nonempty V := hG.nonempty
  rw [resEnergy_eq_two_mul_resSpectralRadius hG, hk.resSpectralRadius_eq]

/-- **Remark (`resreg.tex:387-389`, repaired statement)**: any two `k`-resistance regular graphs of
the same order have equal Kirchhoff index. -/
theorem kirchhoffIndex_eq_of_isResRegularOf {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) {G : SimpleGraph V} {H : SimpleGraph W} {k : ℝ}
    (hG : IsResRegularOf G k) (hH : IsResRegularOf H k) :
    kirchhoffIndex G = kirchhoffIndex H := by
  rw [hG.kirchhoffIndex_eq, hH.kirchhoffIndex_eq, hcard]

end EnergyAndBasicBounds

section StandardGraphs

/-- **Corollary `(i)` (`resreg.tex:401`)**: in the complete graph `⊤` on `V`, the resistance
distance between distinct vertices `i ≠ j` equals `2 / |V|`. -/
theorem resDist_top_of_ne {V : Type*} [Fintype V] {i j : V} (hij : i ≠ j) :
    resDist (⊤ : SimpleGraph V) i j = 2 / (Fintype.card V : ℝ) := by
  classical
  have : Nonempty V := ⟨i⟩
  have hN : Nontrivial V := ⟨⟨i, j, hij⟩⟩
  have hG : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let J := allOnesMatrix V
  have hL : (⊤ : SimpleGraph V).lapMatrix ℝ = n • (1 : Matrix V V ℝ) - J := by
    ext a b
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      J, allOnesMatrix_apply, smul_eq_mul, SimpleGraph.top_adj]
    by_cases hab : a = b
    · subst hab
      simp [n, Nat.cast_sub Fintype.card_pos]
    · simp [hab]
  let M : Matrix V V ℝ := n⁻¹ • (1 : Matrix V V ℝ)
  have hM : ((⊤ : SimpleGraph V).lapMatrix ℝ).IsInnerInverse M := by
    rw [Matrix.isInnerInverse_iff, hL]
    have hJJ : J * J = n • J := by
      simpa [J, n] using (allOnesMatrix_mul_allOnesMatrix (V := V))
    have hLL : (n • (1 : Matrix V V ℝ) - J) * (n • (1 : Matrix V V ℝ) - J) =
        n • (n • (1 : Matrix V V ℝ) - J) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul, smul_sub, sub_self, sub_zero]
    calc (n • (1 : Matrix V V ℝ) - J) * (n⁻¹ • (1 : Matrix V V ℝ)) * (n • (1 : Matrix V V ℝ) - J)
        = n⁻¹ • ((n • (1 : Matrix V V ℝ) - J) * (n • (1 : Matrix V V ℝ) - J)) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = n⁻¹ • (n • (n • (1 : Matrix V V ℝ) - J)) := by rw [hLL]
      _ = n • (1 : Matrix V V ℝ) - J := by rw [smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  rw [resDist_eq_innerInv_entry hG hM i j]
  simp only [M, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, hij, hij.symm, smul_eq_mul,
    mul_one, mul_zero, sub_zero]
  ring

/-- The complete graph `⊤ : SimpleGraph V` is `2 * (|V| - 1) / |V|`-resistance regular. -/
theorem isResRegularOf_top {V : Type*} [Fintype V] [Nonempty V] :
    IsResRegularOf (⊤ : SimpleGraph V) (2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
  classical
  rw [isResRegularOf_iff]
  intro i
  rw [resDegree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), resDist_self,
    zero_add]
  have hcongr : ∑ j ∈ Finset.univ.erase i, resDist (⊤ : SimpleGraph V) i j =
      ∑ _j ∈ Finset.univ.erase i, 2 / (Fintype.card V : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ resDist_top_of_ne (Finset.ne_of_mem_erase hj).symm
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

/-- **Corollary `(i)` (`resreg.tex:394, 401-403`)**: for `n ≥ 1`,
`E_R(K_n) = 4 * (n - 1) / n`. -/
theorem resEnergy_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    resEnergy (⊤ : SimpleGraph (Fin n)) = 4 * ((n : ℝ) - 1) / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
  rw [(isResRegularOf_top (V := Fin n)).resEnergy_eq hconn, Fintype.card_fin]
  ring

private def cycleShiftIso (n : ℕ) [NeZero n] (i : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.subRight i
  map_rel_iff' {a b} := by
    rcases Nat.lt_trichotomy n 2 with hn | rfl | hn
    · have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by omega)⟩
      simp [Subsingleton.elim a b]
    · simp [SimpleGraph.cycleGraph_adj]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right]

private lemma dist_cycleGraph_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    (cycleGraph n).dist 0 j = min j.val (n - j.val) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hwalk_fwd : ∀ (d : ℕ) (x : Fin (m + 3)), x.val = d →
      ∃ w : (cycleGraph (m + 3)).Walk 0 x, w.length = d := by
    intro d
    induction d with
    | zero => intro x hx; obtain rfl : x = 0 := Fin.ext hx; exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro x hx
      have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one _
      have hpred : (x - 1).val = d := by
        rw [Fin.coe_sub_iff_le.mpr (Fin.le_iff_val_le_val.mpr (by omega)), h1]; omega
      obtain ⟨w, hw⟩ := ih (x - 1) hpred
      have hadj : (cycleGraph (m + 3)).Adj (x - 1) x := by
        rw [SimpleGraph.cycleGraph_adj]; right; simp
      exact ⟨w.concat hadj, by simp [hw]⟩
  have hwalk_bwd : ∀ (d : ℕ) (x : Fin (m + 3)), (-x).val = d →
      ∃ w : (cycleGraph (m + 3)).Walk 0 x, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro x hx
      obtain rfl : x = 0 := neg_eq_zero.mp (Fin.ext hx)
      exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro x hx
      have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one _
      have hsucc : (-(x + 1)).val = d := by
        have hne0 : x ≠ 0 := fun h ↦ by subst h; simp at hx
        have hnx0 : (-x).val ≠ 0 := Fin.val_ne_of_ne (neg_ne_zero.mpr hne0)
        rw [neg_add, ← sub_eq_add_neg,
          Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (by omega)), h1]; omega
      obtain ⟨w, hw⟩ := ih (x + 1) hsucc
      have hadj : (cycleGraph (m + 3)).Adj (x + 1) x := by
        rw [SimpleGraph.cycleGraph_adj]; left; simp
      exact ⟨w.concat hadj, by simp [hw]⟩
  have hle1 : (cycleGraph (m + 3)).dist 0 j ≤ j.val := by
    obtain ⟨w, hw⟩ := hwalk_fwd j.val j rfl
    exact hw ▸ SimpleGraph.dist_le w
  have hle2 : (cycleGraph (m + 3)).dist 0 j ≤ m + 3 - j.val := by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hval : (-j).val = m + 3 - j.val := by
        rw [Fin.val_neg]; simp [hj0]
      obtain ⟨w, hw⟩ := hwalk_bwd (m + 3 - j.val) j hval
      exact hw ▸ SimpleGraph.dist_le w
  let f : Fin (m + 3) → ℕ := fun x ↦ min x.val (m + 3 - x.val)
  have hf_step : ∀ a b : Fin (m + 3), (cycleGraph (m + 3)).Adj a b → f b ≤ f a + 1 := by
    intro a b hab
    rw [SimpleGraph.cycleGraph_adj] at hab
    have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one _
    have hadj1 : ∀ u v : Fin (m + 3), v = u + 1 → f v ≤ f u + 1 ∧ f u ≤ f v + 1 := by
      intro u v huv; subst huv
      by_cases hu : u.val + 1 < m + 3
      · have hval : (u + 1).val = u.val + 1 := by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hu]
        dsimp [f]; rw [hval]; omega
      · have hu' : u.val = m + 2 := by omega
        have hval : (u + 1).val = 0 := by rw [Fin.val_add, h1, hu', Nat.mod_self]
        dsimp [f]; rw [hval, hu']; omega
    rcases hab with h | h
    · exact (hadj1 b a ((eq_add_of_sub_eq h).trans (add_comm 1 b))).2
    · exact (hadj1 a b ((eq_add_of_sub_eq h).trans (add_comm 1 a))).1
  have hwalk_ge : ∀ {u v : Fin (m + 3)} (w : (cycleGraph (m + 3)).Walk u v),
      f v ≤ f u + w.length := by
    intro u v w
    induction w with
    | nil => omega
    | @cons a b c hadj w' ih =>
      rw [Walk.length_cons]
      have := hf_step a b hadj
      omega
  have hconn : (cycleGraph (m + 3)).Connected := SimpleGraph.connected_cycleGraph_add_one
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (0 : Fin (m + 3)) j
  have hge := hwalk_ge w
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, zero_add, hw] at hge
  exact le_antisymm (le_min hle1 hle2) hge

private lemma sum_range_id_real (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_real (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_min_self_sub_even (m : ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ j : Fin (2 * m), f (min j.val (2 * m - j.val)) =
      2 * (∑ k ∈ Finset.range m, f k) + f m := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (min k (2 * m - k))),
    show 2 * m = m + m by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range m, f (min k (m + m - k)) = ∑ k ∈ Finset.range m, f k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [min_eq_left (by omega)]
  have h2 : ∑ k ∈ Finset.range m, f (min (m + k) (m + m - (m + k))) =
      ∑ k ∈ Finset.range m, f (m - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [min_eq_right (by omega)]; congr 1; omega
  have h3 : ∑ k ∈ Finset.range m, f (m - k) = ∑ k ∈ Finset.range m, f k + f m := by
    calc ∑ k ∈ Finset.range m, f (m - k)
        = ∑ k ∈ Finset.range m, f (m - k) + f (m - m) := by rw [Nat.sub_self, hf0, add_zero]
      _ = ∑ k ∈ Finset.range (m + 1), f (m - k) := (Finset.sum_range_succ _ m).symm
      _ = ∑ k ∈ Finset.range (m + 1), f k := Finset.sum_range_reflect f (m + 1)
      _ = ∑ k ∈ Finset.range m, f k + f m := Finset.sum_range_succ f m
  rw [h1, h2, h3]; ring

private lemma sum_min_self_sub_odd (m : ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ j : Fin (2 * m + 1), f (min j.val (2 * m + 1 - j.val)) =
      2 * ∑ k ∈ Finset.range (m + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (min k (2 * m + 1 - k))),
    show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range (m + 1), f (min k (m + 1 + m - k)) =
      ∑ k ∈ Finset.range (m + 1), f k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [min_eq_left (by omega)]
  have h2 : ∑ k ∈ Finset.range m, f (min (m + 1 + k) (m + 1 + m - (m + 1 + k))) =
      ∑ k ∈ Finset.range m, f (m - k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [min_eq_right (by omega)]; congr 1; omega
  have h3 : ∑ k ∈ Finset.range m, f (m - k) = ∑ k ∈ Finset.range (m + 1), f k := by
    calc ∑ k ∈ Finset.range m, f (m - k)
        = ∑ k ∈ Finset.range m, f (m - k) + f (m - m) := by rw [Nat.sub_self, hf0, add_zero]
      _ = ∑ k ∈ Finset.range (m + 1), f (m - k) := (Finset.sum_range_succ _ m).symm
      _ = ∑ k ∈ Finset.range (m + 1), f k := Finset.sum_range_reflect f (m + 1)
  rw [h1, h2, h3]; ring

/-- The cycle graph `cycleGraph n` (`n ≥ 3`) is `(n^2 - 1) / 6`-resistance regular. -/
theorem isResRegularOf_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsResRegularOf (cycleGraph n) (((n : ℝ) ^ 2 - 1) / 6) := by
  have : NeZero n := ⟨by omega⟩
  rw [isResRegularOf_iff]
  intro i
  have hiso : resDegree (cycleGraph n) i = resDegree (cycleGraph n) 0 := by
    have h := resDegree_map_iso (cycleShiftIso n i) i
    simpa [cycleShiftIso] using h.symm
  rw [hiso, resDegree_def]
  simp_rw [resDist_cycleGraph hn 0, dist_cycleGraph_zero hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : ∑ j : Fin n, ((n : ℝ) - ((min j.val (n - j.val) : ℕ) : ℝ)) *
      ((min j.val (n - j.val) : ℕ) : ℝ) / (n : ℝ) =
      (∑ j : Fin n, ((min j.val (n - j.val) : ℕ) : ℝ)) -
        (∑ j : Fin n, ((min j.val (n - j.val) : ℕ) : ℝ) ^ 2) / (n : ℝ) := by
    rw [← Finset.sum_div, div_eq_iff hn_ne, sub_mul, div_mul_cancel₀ _ hn_ne, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [sum_min_self_sub_even m (fun k ↦ (k : ℝ)) (by simp),
      sum_min_self_sub_even m (fun k ↦ (k : ℝ) ^ 2) (by simp),
      sum_range_id_real m, sum_range_sq_real m]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hm_ne]; ring
  · rw [sum_min_self_sub_odd m (fun k ↦ (k : ℝ)) (by simp),
      sum_min_self_sub_odd m (fun k ↦ (k : ℝ) ^ 2) (by simp),
      sum_range_id_real (m + 1), sum_range_sq_real (m + 1)]
    push_cast; field_simp [hn_ne]; ring

/-- **Remark (`resreg.tex:387-389`, counterexample)**: not all resistance regular graphs have
the same Kirchhoff index; on 4 vertices `K_4` and `C_4` are both connected and resistance
regular with `Kf(K_4) = 3 ≠ 5 = Kf(C_4)`. -/
theorem exists_isResRegular_kirchhoffIndex_ne :
    ∃ (G H : SimpleGraph (Fin 4)), G.Connected ∧ H.Connected ∧
      IsResRegular G ∧ IsResRegular H ∧ kirchhoffIndex G ≠ kirchhoffIndex H := by
  refine ⟨⊤, cycleGraph 4, SimpleGraph.connected_top, SimpleGraph.connected_cycleGraph_add_one,
    (isResRegular_def _).mpr ⟨_, isResRegularOf_top (V := Fin 4)⟩,
    (isResRegular_def _).mpr ⟨_, isResRegularOf_cycleGraph (n := 4) (by omega)⟩, ?_⟩
  rw [(isResRegularOf_top (V := Fin 4)).kirchhoffIndex_eq,
    (isResRegularOf_cycleGraph (n := 4) (by omega)).kirchhoffIndex_eq, Fintype.card_fin]
  norm_num

/-- **Corollary `(ii)` (`resreg.tex:395, 404-425`)**: for `n ≥ 3`,
`E_R(C_n) = (n^2 - 1) / 3`. -/
theorem resEnergy_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    resEnergy (cycleGraph n) = ((n : ℝ) ^ 2 - 1) / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hconn : (cycleGraph (m + 3)).Connected := SimpleGraph.connected_cycleGraph_add_one
  rw [(isResRegularOf_cycleGraph (n := m + 3) (by omega)).resEnergy_eq hconn]
  ring

private def twoPartsEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin 2 × Fin n where
  toFun
    | .inl j => (0, j)
    | .inr j => (1, j)
  invFun p := if p.1 = 0 then .inl p.2 else .inr p.2
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨a, j⟩; fin_cases a <;> simp

private lemma connected_completeEquipartiteGraph_two {n : ℕ} (hn : 1 ≤ n) :
    (completeEquipartiteGraph 2 n).Connected := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    have h1 : (completeEquipartiteGraph 2 n).Adj (a, x) (1 - a, (0 : Fin n)) := by
      change a ≠ 1 - a; fin_cases a <;> decide
    have h2 : (completeEquipartiteGraph 2 n).Adj (1 - a, (0 : Fin n)) (a, y) := by
      change 1 - a ≠ a; fin_cases a <;> decide
    exact h1.reachable.trans h2.reachable
  · exact Adj.reachable hab

/-- **Corollary `(iii)` (`resreg.tex:396, 426-453`)**: for `n ≥ 1`,
`E_R(K_{n,n}) = (8 * n - 6) / n`. -/
theorem resEnergy_completeBipartite_self {n : ℕ} (hn : 1 ≤ n) :
    resEnergy (completeEquipartiteGraph 2 n) = (8 * (n : ℝ) - 6) / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨0⟩
  have hG : (completeEquipartiteGraph 2 n).Connected := connected_completeEquipartiteGraph_two hn
  let e := twoPartsEquiv n
  let J := allOnesMatrix (Fin n)
  let L₁ : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let L₂ : Matrix (Fin n) (Fin n) ℝ := -J
  let L₃ : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hL : ((completeEquipartiteGraph 2 n).lapMatrix ℝ).reindex e.symm e.symm =
      Matrix.fromBlocks L₁ L₂ L₂ᵀ L₃ := by
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.degree_completeEquipartiteGraph, SimpleGraph.completeEquipartiteGraph_adj]
    rcases x with i | i <;> rcases y with j | j <;>
      simp [e, twoPartsEquiv, L₁, L₂, L₃, J, allOnesMatrix_apply, Matrix.one_apply]
  have hcols : ∀ i : Fin n, (∀ j : Fin n, L₂ i j = -1) ∨ (∀ j : Fin n, L₂ i j = 0) :=
    fun _ ↦ Or.inl fun _ ↦ by simp [L₂, J]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL₁_inv : L₁⁻¹ = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [show L₁ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul])
  have hJT : Jᵀ = J := by ext a b; simp [J]
  have hJJ : J * J = (n : ℝ) • J := by
    simpa [J, Fintype.card_fin] using (allOnesMatrix_mul_allOnesMatrix (V := Fin n))
  let S : Matrix (Fin n) (Fin n) ℝ := (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - J
  have hS_eq : L₃ - L₂ᵀ * L₁⁻¹ * L₂ = S := by
    have hL₂T : L₂ᵀ = -J := by simp [L₂, hJT]
    rw [hL₂T, hL₁_inv]
    change (n : ℝ) • 1 - (-J) * ((n : ℝ)⁻¹ • 1) * (-J) = S
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hJJ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b; simp [S, J, Matrix.one_apply, eq_comm]
  have hSS : S * S = (n : ℝ) • S := by
    simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul, smul_sub, sub_self, sub_zero]
  let X : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ) ^ 2)⁻¹ • S
  have hS_pinv : S.hermitianPseudoInverse = X := by
    refine (Matrix.eq_hermitianPseudoInverse_of_penrose hS_herm ?_ ?_ ?_ ?_).symm
    · calc S * X * S = ((n : ℝ) ^ 2)⁻¹ • (S * S * S) := by
            simp only [X, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((n : ℝ) ^ 2)⁻¹ • ((n : ℝ) • ((n : ℝ) • S)) := by rw [hSS, Matrix.smul_mul, hSS]
        _ = S := by rw [smul_smul, smul_smul]; field_simp [hn_ne]; rw [one_smul]
    · calc X * S * X = (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) • (S * S * S) := by
            simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2)⁻¹) • ((n : ℝ) • ((n : ℝ) • S)) := by
            rw [hSS, Matrix.smul_mul, hSS]
        _ = X := by simp only [X, smul_smul]; congr 1; field_simp [hn_ne]
    · rw [show S * X = (n : ℝ)⁻¹ • S by
          simp only [X, Matrix.mul_smul, hSS, smul_smul]; congr 1; field_simp [hn_ne],
        Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.isHermitian_iff_isSymm.mp hS_herm |>.eq]
    · rw [show X * S = (n : ℝ)⁻¹ • S by
          simp only [X, Matrix.smul_mul, hSS, smul_smul]; congr 1; field_simp [hn_ne],
        Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.isHermitian_iff_isSymm.mp hS_herm |>.eq]
  have hinner := isInnerInverse_lapMatrix_reindex_of_const_cols hG e hL hcols
  rw [hS_eq, hS_pinv, hL₁_inv] at hinner
  set M := Matrix.reindex e e
    (Matrix.fromBlocks ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 X)
  have hdist : ∀ a b : Fin 2, ∀ i j : Fin n,
      resDist (completeEquipartiteGraph 2 n) (a, i) (b, j) =
        if (a, i) = (b, j) then 0
        else if a = b then 2 / (n : ℝ) else (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    intro a b i j
    rw [resDist_eq_innerInv_entry hG hinner (a, i) (b, j)]
    have hMa : ∀ p q : Fin n, M (0, p) (0, q) = if p = q then (n : ℝ)⁻¹ else 0 := fun p q ↦ by
      simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, twoPartsEquiv, Matrix.one_apply]
    have hMb : ∀ p q : Fin n,
        M (1, p) (1, q) = ((n : ℝ) ^ 2)⁻¹ * ((if p = q then (n : ℝ) else 0) - 1) := fun p q ↦ by
      simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, twoPartsEquiv, X, S, J,
        Matrix.one_apply]
    have hM01 : ∀ p q : Fin n, M (0, p) (1, q) = 0 := fun p q ↦ by
      simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, twoPartsEquiv]
    have hM10 : ∀ p q : Fin n, M (1, p) (0, q) = 0 := fun p q ↦ by
      simp [M, Matrix.reindex_apply, Matrix.submatrix_apply, e, twoPartsEquiv]
    fin_cases a <;> fin_cases b
    · by_cases hij : i = j
      · subst hij; simp [hMa]
      · simp [hij, hMa, Ne.symm hij]; ring
    · simp [hMa, hMb, hM01, hM10]; field_simp [hn_ne]; ring
    · simp [hMa, hMb, hM01, hM10]; field_simp [hn_ne]; ring
    · by_cases hij : i = j
      · subst hij; simp [hMb]
      · simp [hij, hMb, Ne.symm hij]; field_simp [hn_ne]; ring
  have hreg : IsResRegularOf (completeEquipartiteGraph 2 n) ((4 * (n : ℝ) - 3) / (n : ℝ)) := by
    rw [isResRegularOf_iff]
    rintro ⟨a, i⟩
    rw [resDegree_def, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hs0 : ∑ j : Fin n, resDist (completeEquipartiteGraph 2 n) (a, i) (0, j) =
        if a = 0 then 2 * ((n : ℝ) - 1) / (n : ℝ) else (2 * (n : ℝ) - 1) / (n : ℝ) := by
      fin_cases a
      · dsimp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), resDist_self, zero_add]
        have hc : ∑ j ∈ Finset.univ.erase i, resDist (completeEquipartiteGraph 2 n) (0, i) (0, j) =
            ∑ _j ∈ Finset.univ.erase i, 2 / (n : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hdist 0 0 i j]; simp [Prod.mk.injEq, (Finset.ne_of_mem_erase hj).symm]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        ring
      · dsimp
        have hc : ∑ j : Fin n, resDist (completeEquipartiteGraph 2 n) (1, i) (0, j) =
            ∑ _j : Fin n, (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hdist 1 0 i j]; simp [Prod.mk.injEq]
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
    have hs1 : ∑ j : Fin n, resDist (completeEquipartiteGraph 2 n) (a, i) (1, j) =
        if a = 1 then 2 * ((n : ℝ) - 1) / (n : ℝ) else (2 * (n : ℝ) - 1) / (n : ℝ) := by
      fin_cases a
      · dsimp
        have hc : ∑ j : Fin n, resDist (completeEquipartiteGraph 2 n) (0, i) (1, j) =
            ∑ _j : Fin n, (2 * (n : ℝ) - 1) / (n : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hdist 0 1 i j]; simp [Prod.mk.injEq]
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_ne]
      · dsimp
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), resDist_self, zero_add]
        have hc : ∑ j ∈ Finset.univ.erase i, resDist (completeEquipartiteGraph 2 n) (1, i) (1, j) =
            ∑ _j ∈ Finset.univ.erase i, 2 / (n : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hdist 1 1 i j]; simp [Prod.mk.injEq, (Finset.ne_of_mem_erase hj).symm]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
        ring
    rw [hs0, hs1]; fin_cases a <;> dsimp <;> ring
  rw [hreg.resEnergy_eq hG]
  ring

end StandardGraphs

end Papers.arxiv_2405_18177
