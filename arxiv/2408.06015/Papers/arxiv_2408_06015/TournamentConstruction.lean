module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Grzesik, Vojtěch Rödl, and Jan Volec, "Subgraphs with a positive minimum semidegree in
digraphs with large outdegree", arXiv:2408.06015v2, https://arxiv.org/abs/2408.06015v2 (DOI:
10.5802/igt.14). Original paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.06015/README.md. -/

public import PaperLib.Combinatorics.Digraph.Subgraph
public import Mathlib.Analysis.Real.Sqrt

/-!
# Extremal Tournaments With Small Subgraph Semidegree

Formalization under standard Lean axioms of the extremal tournament constructions from
Andrzej Grzesik, Vojtěch Rödl, and Jan Volec,
*Subgraphs with a positive minimum semidegree in digraphs with large outdegree*
(`ordeg.tex`):

1. **Base tournament `T₀` on `n₀ = (k + 1) * d + l` vertices**:
   for `0 < k`, `0 < l`, `d = 2 * k * l - 1`, partitions `Fin l ⊕ (Fin (k * d) ⊕ Fin d)` into
   transitive parts `A` (`|A| = l`), `B` (`|B| = k * d`), `C` (`|C| = d`), with `B → A`, `A → C`,
   and the `l`-fold wrap-around block assignment from `C` to `B` (`baseCtoB`), transferred to
   `Fin n₀` (`baseTournament`). Proves `IsTournament`, `minOutDegree = d`, and
   `H.minSemidegree ≤ l` for every `H : (baseTournament k l).Subgraph`.
2. **Extended tournament `T` on `n ≥ n₀` vertices**:
   adjoins `n - n₀` transitive source vertices (`addSources`) beating everything in `T₀`
   and each other downward (`extendedTournament`), proving the universal subgraph
   semidegree bound
   (`exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le`) for all
   `n ≥ n₀` and the sharp ratio bound
   (`exists_isTournament_minOutDegree_eq_and_le_ratio_bound`) under
   `(n : ℝ) ≤ (1 + (k + 1) / k^2) * k * d` (in particular at `n = n₀`).
3. **Compiling erratum disproof**:
   `not_forall_ge_construction_ratio_bound` refutes the printed universal ratio bound for
   all `n ≥ n₀` at `k = 1`, `l = 1`, `n = 4`.
4. **`l = 1` specialization and rational dense construction**:
   `exists_isTournament_minSemidegree_le_one`, the `√(2n) - 2` threshold witness at `n₀`,
   and `exists_isTournament_dense_rational_bound` for every rational `0 < α ≤ 1 / 4`.

## Main declarations

- `baseCtoB`, `baseTournamentSum`, `baseTournamentEquiv`,
  `baseTournament`, `isTournament_baseTournament`,
  `minOutDegree_baseTournament`, `Subgraph.minSemidegree_le_of_baseTournament`
- `addSources`, `extendedEquiv`, `extendedTournament`,
  `exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le`,
  `exists_isTournament_minOutDegree_eq_and_le_ratio_bound`,
  `exists_isTournament_minOutDegree_eq_and_le_ratio_bound_base`
- `not_forall_ge_construction_ratio_bound`
- `exists_isTournament_minSemidegree_le_one`,
  `exists_isTournament_sqrt_sub_two_lt_minOutDegree_minSemidegree_le_one`,
  `exists_isTournament_dense_rational_bound`

## Source correspondence

- `ordeg.tex`:
  - Section 1.2 (lines 112–123): `exists_isTournament_minSemidegree_le_one`,
    `exists_isTournament_sqrt_sub_two_lt_minOutDegree_minSemidegree_le_one`.
  - Section 3 (`\label{prop:construction}`, lines 228–281): `baseTournament`,
    `extendedTournament`,
    `exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le`,
    `exists_isTournament_minOutDegree_eq_and_le_ratio_bound`,
    `exists_isTournament_minOutDegree_eq_and_le_ratio_bound_base`,
    `not_forall_ge_construction_ratio_bound`.
  - Section 4 (`\label{eq:construction_dense}`, lines 291–303):
    `exists_isTournament_dense_rational_bound`.

-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2408_06015

open Digraph

/-! ### 1. Bipartite Block Orientation and Base Tournament `T₀` -/

section BaseTournament

/-- Directed bipartite orientation from `C = Fin (2 * k * l - 1)` to `B = Fin (k * (2 * k * l - 1))`
assigning to each `c` the contiguous block `[c * (c + 1) / 2, (c + 1) * (c + 2) / 2)` of length
`c + 1` in the `l`-fold concatenation of `B`. -/
def baseCtoB (k l : ℕ) (c : Fin (2 * k * l - 1)) (b : Fin (k * (2 * k * l - 1))) : Prop :=
  ∃ q : Fin l,
    c.val * (c.val + 1) / 2 ≤ q.val * (k * (2 * k * l - 1)) + b.val ∧
      q.val * (k * (2 * k * l - 1)) + b.val < (c.val + 1) * (c.val + 2) / 2

/-- Definitional unfolding of `baseCtoB`. -/
lemma baseCtoB_def (k l : ℕ) (c : Fin (2 * k * l - 1)) (b : Fin (k * (2 * k * l - 1))) :
    baseCtoB k l c b =
      ∃ q : Fin l,
        c.val * (c.val + 1) / 2 ≤ q.val * (k * (2 * k * l - 1)) + b.val ∧
          q.val * (k * (2 * k * l - 1)) + b.val < (c.val + 1) * (c.val + 2) / 2 := rfl

/-- Characterization of `baseCtoB`. -/
@[simp, grind =] theorem baseCtoB_iff (k l : ℕ) (c : Fin (2 * k * l - 1))
    (b : Fin (k * (2 * k * l - 1))) :
    baseCtoB k l c b ↔
      ∃ q : Fin l,
        c.val * (c.val + 1) / 2 ≤ q.val * (k * (2 * k * l - 1)) + b.val ∧
          q.val * (k * (2 * k * l - 1)) + b.val < (c.val + 1) * (c.val + 2) / 2 := .rfl

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private lemma two_mul_tri (m : ℕ) : 2 * tri m = m * (m + 1) := by
  dsimp [tri]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

private lemma tri_succ (m : ℕ) : tri (m + 1) = tri m + (m + 1) := by
  have h1 := two_mul_tri m; have h2 := two_mul_tri (m + 1)
  have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  omega

private lemma tri_mono : Monotone tri := fun _ _ hab ↦
  Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

private lemma d_pos_of_pos {k l : ℕ} (hk : 0 < k) (hl : 0 < l) : 0 < 2 * k * l - 1 := by
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl
  have h2kl : 2 * k * l = 2 * (k * l) := by ring
  omega

private lemma l_le_d_of_pos {k l : ℕ} (hk : 0 < k) : l ≤ 2 * k * l - 1 := by
  have hkl : l ≤ k * l := Nat.le_mul_of_pos_left l hk
  have h2kl : 2 * k * l = 2 * (k * l) := by ring
  omega

private lemma tri_d_eq {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    tri (2 * k * l - 1) = l * (k * (2 * k * l - 1)) := by
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl; have h2kl : 2 * k * l = 2 * (k * l) := by ring
  have hd1 : (2 * k * l - 1) + 1 = 2 * k * l := by omega
  have h2 := two_mul_tri (2 * k * l - 1); rw [hd1] at h2
  have hmul : (2 * k * l - 1) * (2 * k * l) = 2 * (l * (k * (2 * k * l - 1))) := by ring
  omega

private lemma exists_unique_tri_interval :
    ∀ (j m : ℕ), m < tri j → ∃! c : Fin j, tri c.val ≤ m ∧ m < tri (c.val + 1)
  | 0, _, hm => by simp [tri] at hm
  | j + 1, m, hm => by
    rw [tri_succ] at hm
    by_cases hm_lt : m < tri j
    · obtain ⟨c, hc, huniq⟩ := exists_unique_tri_interval j m hm_lt
      refine ⟨c.castSucc, hc, fun c' hc' ↦ ?_⟩
      by_cases hlast : c'.val = j
      · have hle : tri j ≤ m := hlast ▸ hc'.1; omega
      · have hc'_lt : c'.val < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c'.isLt) hlast
        exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val (huniq ⟨c'.val, hc'_lt⟩ hc'))
    · refine ⟨⟨j, Nat.lt_succ_self j⟩, ⟨le_of_not_gt hm_lt, (tri_succ j).symm ▸ hm⟩,
        fun c' hc' ↦ ?_⟩
      by_contra hne
      have hc'_lt : c'.val < j :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c'.isLt) (fun h ↦ hne (Fin.ext h))
      have hle : tri (c'.val + 1) ≤ tri j := tri_mono hc'_lt
      omega

private lemma card_baseCtoB_in {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (b : Fin (k * (2 * k * l - 1))) :
    ({c : Fin (2 * k * l - 1) | baseCtoB k l c b}).ncard = l := by
  let d := 2 * k * l - 1
  have htri : tri d = l * (k * d) := tri_d_eq hk hl
  have huniq : ∀ q : Fin l,
      ∃! c : Fin d, tri c.val ≤ q.val * (k * d) + b.val ∧
        q.val * (k * d) + b.val < tri (c.val + 1) := fun q ↦ by
    apply exists_unique_tri_interval d (q.val * (k * d) + b.val)
    rw [htri]
    calc
      q.val * (k * d) + b.val < q.val * (k * d) + k * d := Nat.add_lt_add_left b.isLt _
      _ = (q.val + 1) * (k * d) := by ring
      _ ≤ l * (k * d) := Nat.mul_le_mul_right (k * d) q.isLt
  classical
  let f : Fin l → Fin d := fun q ↦ Classical.choose (huniq q)
  have hf_spec : ∀ q : Fin l,
      tri (f q).val ≤ q.val * (k * d) + b.val ∧
        q.val * (k * d) + b.val < tri ((f q).val + 1) :=
    fun q ↦ (Classical.choose_spec (huniq q)).1
  have hf_inj : Injective f := by
    have hlt_ne : ∀ {q₁ q₂ : Fin l}, q₁.val < q₂.val → f q₁ ≠ f q₂ := by
      intro q₁ q₂ hlt hEq
      have h₁ := hf_spec q₁; have h₂ := hf_spec q₂; rw [hEq] at h₁
      have hcd : (f q₂).val + 1 ≤ k * d := (f q₂).isLt.trans_le (Nat.le_mul_of_pos_left d hk)
      have hs := tri_succ (f q₂).val
      have hle : q₁.val * (k * d) + b.val + k * d ≤ q₂.val * (k * d) + b.val := calc
        q₁.val * (k * d) + b.val + k * d = (q₁.val + 1) * (k * d) + b.val := by ring
        _ ≤ q₂.val * (k * d) + b.val := Nat.add_le_add_right (Nat.mul_le_mul_right _ hlt) _
      omega
    intro q₁ q₂ hEq; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    exacts [hlt_ne hlt hEq, hlt_ne hgt hEq.symm]
  have hrange : {c : Fin d | baseCtoB k l c b} = Set.range f := by
    ext c; simp only [Set.mem_ofPred_eq, baseCtoB_iff, Set.mem_range]
    exact ⟨fun ⟨q, hq1, hq2⟩ ↦ ⟨q, ((Classical.choose_spec (huniq q)).2 c ⟨hq1, hq2⟩).symm⟩,
      fun ⟨q, hq⟩ ↦ hq ▸ ⟨q, (hf_spec q).1, (hf_spec q).2⟩⟩
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_baseCtoB_out {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (c : Fin (2 * k * l - 1)) :
    ({b : Fin (k * (2 * k * l - 1)) | baseCtoB k l c b}).ncard = c.val + 1 := by
  let d := 2 * k * l - 1
  have hkd_pos : 0 < k * d := Nat.mul_pos hk (d_pos_of_pos hk hl)
  have htri : tri d = l * (k * d) := tri_d_eq hk hl
  let g : Fin (c.val + 1) → Fin (k * d) :=
    fun t ↦ ⟨(tri c.val + t.val) % (k * d), Nat.mod_lt _ hkd_pos⟩
  have hg_inj : Injective g := by
    intro t₁ t₂ hEq
    have hmod : (tri c.val + t₁.val) % (k * d) = (tri c.val + t₂.val) % (k * d) :=
      congrArg Fin.val hEq
    wlog hle : t₁.val ≤ t₂.val generalizing t₁ t₂ with H
    · exact (H hEq.symm hmod.symm (le_of_not_ge hle)).symm
    have hdiff_lt : t₂.val - t₁.val < k * d := by
      have hc : c.val + 1 ≤ k * d := c.isLt.trans_le (Nat.le_mul_of_pos_left d hk)
      omega
    have hq_le : (tri c.val + t₁.val) / (k * d) ≤ (tri c.val + t₂.val) / (k * d) :=
      Nat.div_le_div_right (Nat.add_le_add_left hle _)
    have hdiv1 := Nat.div_add_mod (tri c.val + t₁.val) (k * d)
    have hdiv2 := Nat.div_add_mod (tri c.val + t₂.val) (k * d)
    by_cases hq_eq : (tri c.val + t₁.val) / (k * d) = (tri c.val + t₂.val) / (k * d)
    · have hsum : tri c.val + t₁.val = tri c.val + t₂.val := by rw [← hdiv1, ← hdiv2, hq_eq, hmod]
      exact Fin.ext (by omega)
    · have hq_lt : (tri c.val + t₁.val) / (k * d) + 1 ≤ (tri c.val + t₂.val) / (k * d) :=
        Nat.lt_of_le_of_ne hq_le hq_eq
      have hbig : k * d + (tri c.val + t₁.val) ≤ tri c.val + t₂.val := calc
        k * d + (tri c.val + t₁.val)
            = k * d * ((tri c.val + t₁.val) / (k * d) + 1) +
                (tri c.val + t₁.val) % (k * d) := by linarith [hdiv1]
        _ ≤ k * d * ((tri c.val + t₂.val) / (k * d)) + (tri c.val + t₂.val) % (k * d) := by
          rw [hmod]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq_lt) _
        _ = tri c.val + t₂.val := hdiv2
      omega
  have hrange : {b : Fin (k * d) | baseCtoB k l c b} = Set.range g := by
    ext b; simp only [Set.mem_ofPred_eq, baseCtoB_iff, Set.mem_range]
    constructor
    · rintro ⟨q, hq1, hq2⟩
      have hq1' : tri c.val ≤ q.val * (k * d) + b.val := hq1
      have hq2' : q.val * (k * d) + b.val < tri c.val + (c.val + 1) := by rwa [← tri_succ]
      let t : ℕ := q.val * (k * d) + b.val - tri c.val
      refine ⟨⟨t, by omega⟩, Fin.ext ?_⟩
      change (tri c.val + t) % (k * d) = b.val
      have hsub : tri c.val + t = b.val + (k * d) * q.val := by
        dsimp [t]; rw [Nat.add_sub_cancel' hq1']; ring
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    · rintro ⟨t, rfl⟩
      have hm_lt : tri c.val + t.val < l * (k * d) := by
        rw [← htri]; have hle : tri (c.val + 1) ≤ tri d := tri_mono c.isLt
        rw [tri_succ] at hle; omega
      have hdiv := Nat.div_add_mod (tri c.val + t.val) (k * d); have hsucc := tri_succ c.val
      refine ⟨⟨(tri c.val + t.val) / (k * d), (Nat.div_lt_iff_lt_mul hkd_pos).mpr hm_lt⟩, ?_, ?_⟩
      · dsimp only [g]
        change tri c.val ≤
          (tri c.val + t.val) / (k * d) * (k * d) + (tri c.val + t.val) % (k * d)
        linarith
      · dsimp only [g]
        change (tri c.val + t.val) / (k * d) * (k * d) + (tri c.val + t.val) % (k * d) <
          tri (c.val + 1)
        linarith [t.isLt]
  rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Base tournament on `Fin l ⊕ (Fin (k * (2 * k * l - 1)) ⊕ Fin (2 * k * l - 1))` with parts
`A` (`Fin l`), `B` (`Fin (k * d)`), and `C` (`Fin d`), transitive within each part, `B → A`,
`A → C`, and `C → B` given by `baseCtoB`. -/
def baseTournamentSum (k l : ℕ) :
    Digraph (Fin l ⊕ (Fin (k * (2 * k * l - 1)) ⊕ Fin (2 * k * l - 1))) where
  Adj x y := match x, y with
    | .inl a₁, .inl a₂ => a₁ < a₂
    | .inl _, .inr (.inl _) => False
    | .inl _, .inr (.inr _) => True
    | .inr (.inl _), .inl _ => True
    | .inr (.inl b₁), .inr (.inl b₂) => b₁ < b₂
    | .inr (.inl b), .inr (.inr c) => ¬ baseCtoB k l c b
    | .inr (.inr _), .inl _ => False
    | .inr (.inr c), .inr (.inl b) => baseCtoB k l c b
    | .inr (.inr c₁), .inr (.inr c₂) => c₁ < c₂

/-- Definitional unfolding of `baseTournamentSum`. -/
lemma baseTournamentSum_def (k l : ℕ) :
    baseTournamentSum k l =
      ⟨fun x y ↦ match x, y with
        | .inl a₁, .inl a₂ => a₁ < a₂
        | .inl _, .inr (.inl _) => False
        | .inl _, .inr (.inr _) => True
        | .inr (.inl _), .inl _ => True
        | .inr (.inl b₁), .inr (.inl b₂) => b₁ < b₂
        | .inr (.inl b), .inr (.inr c) => ¬ baseCtoB k l c b
        | .inr (.inr _), .inl _ => False
        | .inr (.inr c), .inr (.inl b) => baseCtoB k l c b
        | .inr (.inr c₁), .inr (.inr c₂) => c₁ < c₂⟩ := rfl

@[simp, grind =] theorem baseTournamentSum_adj_inl_inl (k l : ℕ) (a₁ a₂ : Fin l) :
    (baseTournamentSum k l).Adj (.inl a₁) (.inl a₂) ↔ a₁ < a₂ := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inl_inr_inl (k l : ℕ) (a : Fin l)
    (b : Fin (k * (2 * k * l - 1))) :
    (baseTournamentSum k l).Adj (.inl a) (.inr (.inl b)) ↔ False := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inl_inr_inr (k l : ℕ) (a : Fin l)
    (c : Fin (2 * k * l - 1)) :
    (baseTournamentSum k l).Adj (.inl a) (.inr (.inr c)) ↔ True := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inl_inl (k l : ℕ)
    (b : Fin (k * (2 * k * l - 1))) (a : Fin l) :
    (baseTournamentSum k l).Adj (.inr (.inl b)) (.inl a) ↔ True := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inl_inr_inl (k l : ℕ)
    (b₁ b₂ : Fin (k * (2 * k * l - 1))) :
    (baseTournamentSum k l).Adj (.inr (.inl b₁)) (.inr (.inl b₂)) ↔ b₁ < b₂ := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inl_inr_inr (k l : ℕ)
    (b : Fin (k * (2 * k * l - 1))) (c : Fin (2 * k * l - 1)) :
    (baseTournamentSum k l).Adj (.inr (.inl b)) (.inr (.inr c)) ↔ ¬ baseCtoB k l c b := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inr_inl (k l : ℕ)
    (c : Fin (2 * k * l - 1)) (a : Fin l) :
    (baseTournamentSum k l).Adj (.inr (.inr c)) (.inl a) ↔ False := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inr_inr_inl (k l : ℕ)
    (c : Fin (2 * k * l - 1)) (b : Fin (k * (2 * k * l - 1))) :
    (baseTournamentSum k l).Adj (.inr (.inr c)) (.inr (.inl b)) ↔ baseCtoB k l c b := .rfl
@[simp, grind =] theorem baseTournamentSum_adj_inr_inr_inr_inr (k l : ℕ)
    (c₁ c₂ : Fin (2 * k * l - 1)) :
    (baseTournamentSum k l).Adj (.inr (.inr c₁)) (.inr (.inr c₂)) ↔ c₁ < c₂ := .rfl

/-- For every `k, l : ℕ`, `baseTournamentSum k l` is a tournament. -/
theorem isTournament_baseTournamentSum (k l : ℕ) : (baseTournamentSum k l).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
  · rcases x with a | (b | c) <;> simp
  · rcases x with a₁ | (b₁ | c₁) <;> rcases y with a₂ | (b₂ | c₂) <;> simp
    · have hne' := Fin.val_ne_of_ne fun h ↦ hne (congrArg Sum.inl h)
      simp only [Fin.lt_def]; omega
    · have hne' := Fin.val_ne_of_ne fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h)
      simp only [Fin.lt_def]; omega
    · have hne' := Fin.val_ne_of_ne fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)
      simp only [Fin.lt_def]; omega

private lemma outDegree_baseTournamentSum_C {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (c : Fin (2 * k * l - 1)) :
    (baseTournamentSum k l).outDegree (.inr (.inr c)) = 2 * k * l - 1 := by
  let d := 2 * k * l - 1
  rw [outDegree_def]
  let S₁ : Set (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) :=
    (fun b ↦ Sum.inr (.inl b)) '' {b : Fin (k * d) | baseCtoB k l c b}
  let S₂ : Set (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) :=
    (fun c' ↦ Sum.inr (.inr c')) '' {c' : Fin d | c < c'}
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨b, -, rfl⟩ ⟨c', -, hEq⟩
    exact Sum.inl_ne_inr (Sum.inr.inj hEq).symm
  have heq : (baseTournamentSum k l).outNeighborSet (.inr (.inr c)) = S₁ ∪ S₂ := by
    ext x; rcases x with a | (b | c') <;> simp [S₁, S₂, Set.mem_image]
  have hS₁ : S₁.ncard = c.val + 1 := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))]
    exact card_baseCtoB_out hk hl c
  have hS₂ : S₂.ncard = d - (c.val + 1) := by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))]
    let f : Fin (d - (c.val + 1)) → Fin d :=
      fun t ↦ ⟨c.val + 1 + t.val, by have := t.isLt; omega⟩
    have hf_inj : Injective f := fun t₁ t₂ h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hrg : {c' : Fin d | c < c'} = Set.range f := by
      ext c'; simp only [Set.mem_ofPred_eq, Set.mem_range, Fin.lt_def, Fin.ext_iff]
      exact ⟨fun hlt ↦ ⟨⟨c'.val - (c.val + 1), by have := c'.isLt; omega⟩,
          by dsimp [f]; omega⟩, fun ⟨t, ht⟩ ↦ by dsimp [f] at ht; omega⟩
    rw [hrg, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hS₁, hS₂]
  exact Nat.add_sub_of_le (Nat.succ_le_of_lt c.isLt)

private lemma minOutDegree_baseTournamentSum {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (baseTournamentSum k l).minOutDegree = 2 * k * l - 1 := by
  let d := 2 * k * l - 1
  have hd_pos : 0 < d := d_pos_of_pos hk hl
  have hld : l ≤ d := l_le_d_of_pos hk
  have : Nonempty (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) := ⟨.inl ⟨0, hl⟩⟩
  have hge : ∀ x, d ≤ (baseTournamentSum k l).outDegree x := by
    rintro (a | (b | c))
    · rw [outDegree_def]
      have hsub : (fun c ↦ Sum.inr (.inr c)) '' (Set.univ : Set (Fin d)) ⊆
          (baseTournamentSum k l).outNeighborSet (.inl a) := by
        rintro _ ⟨c, -, rfl⟩; simp
      calc
        d = (Set.univ : Set (Fin d)).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        _ = ((fun c ↦ Sum.inr (.inr c)) '' (Set.univ : Set (Fin d))).ncard :=
          (Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))).symm
        _ ≤ ((baseTournamentSum k l).outNeighborSet (.inl a)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    · rw [outDegree_def]
      let S₁ : Set (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) := Sum.inl '' (Set.univ : Set (Fin l))
      let S₂ : Set (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) :=
        (fun c ↦ Sum.inr (.inr c)) '' {c : Fin d | ¬ baseCtoB k l c b}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Set.disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨c, -, hEq⟩
        exact Sum.inl_ne_inr hEq.symm
      have hsub : S₁ ∪ S₂ ⊆ (baseTournamentSum k l).outNeighborSet (.inr (.inl b)) := by
        rintro x (⟨a, _, rfl⟩ | ⟨c, hc, rfl⟩)
        · rw [mem_outNeighborSet_iff, baseTournamentSum_adj_inr_inl_inl]; trivial
        · rw [mem_outNeighborSet_iff, baseTournamentSum_adj_inr_inl_inr_inr]; exact hc
      have hS₁ : S₁.ncard = l := by
        rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      have hS₂ : S₂.ncard = d - l := by
        rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))]
        have hcomp := Set.ncard_add_ncard_compl {c : Fin d | baseCtoB k l c b}
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_baseCtoB_in hk hl b] at hcomp
        change ({c : Fin d | baseCtoB k l c b}ᶜ).ncard = d - l; omega
      calc
        d = l + (d - l) := (Nat.add_sub_of_le hld).symm
        _ = S₁.ncard + S₂.ncard := by rw [hS₁, hS₂]
        _ = (S₁ ∪ S₂).ncard := (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
        _ ≤ ((baseTournamentSum k l).outNeighborSet (.inr (.inl b))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    · exact (outDegree_baseTournamentSum_C hk hl c).ge
  exact le_antisymm
    (((baseTournamentSum k l).minOutDegree_le _).trans_eq
      (outDegree_baseTournamentSum_C hk hl ⟨0, hd_pos⟩))
    (le_minOutDegree_iff.mpr hge)

private lemma subgraph_minSemidegree_le_baseTournamentSum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (H : (baseTournamentSum k l).Subgraph) : H.minSemidegree ≤ l := by
  let d := 2 * k * l - 1
  rcases H.verts.eq_empty_or_nonempty with hemp | hne
  · rw [H.eq_bot_iff_verts_eq_empty.mpr hemp, Subgraph.minSemidegree_bot]
    exact Nat.zero_le l
  · classical
    let SB : Finset (Fin (k * d)) := Finset.univ.filter fun b ↦ Sum.inr (.inl b) ∈ H.verts
    by_cases hB : SB.Nonempty
    · let b₀ := SB.min' hB
      have hb₀_mem : Sum.inr (.inl b₀) ∈ H.verts := (Finset.mem_filter.mp (SB.min'_mem hB)).2
      have hsub : H.inNeighborSet (.inr (.inl b₀)) ⊆
          (fun c ↦ Sum.inr (.inr c)) '' {c : Fin d | baseCtoB k l c b₀} := by
        intro u hu
        have hu_verts : u ∈ H.verts := H.head_vert hu
        have hu_adj : (baseTournamentSum k l).Adj u (.inr (.inl b₀)) := H.adj_sub hu
        dsimp only [d] at hu_adj b₀
        rcases u with a | (b | c)
        · exact hu_adj.elim
        · rw [baseTournamentSum_adj_inr_inl_inr_inl] at hu_adj
          exact (not_lt_of_ge (SB.min'_le b (Finset.mem_filter.mpr ⟨mem_univ b, hu_verts⟩))
            hu_adj).elim
        · rw [baseTournamentSum_adj_inr_inr_inr_inl] at hu_adj
          exact ⟨c, hu_adj, rfl⟩
      have hin_le : H.inDegree (.inr (.inl b₀)) ≤ l := by
        rw [Subgraph.inDegree_def]
        calc
          (H.inNeighborSet (.inr (.inl b₀))).ncard
              ≤ ((fun c ↦ Sum.inr (.inr c)) '' {c : Fin d | baseCtoB k l c b₀}).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = ({c : Fin d | baseCtoB k l c b₀}).ncard :=
            Set.ncard_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h))
          _ = l := card_baseCtoB_in hk hl b₀
      exact (H.minSemidegree_le_inDegree hb₀_mem).trans hin_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hnoB : ∀ b : Fin (k * d), Sum.inr (.inl b) ∉ H.verts := fun b hb ↦ by
        have hmem : b ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
        rw [hB] at hmem; exact Finset.notMem_empty b hmem
      let pos : Fin l ⊕ (Fin (k * d) ⊕ Fin d) → ℕ
        | .inl a => a.val | .inr (.inl _) => 0 | .inr (.inr c) => l + c.val
      let SV : Finset (Fin l ⊕ (Fin (k * d) ⊕ Fin d)) := Finset.univ.filter fun u ↦ u ∈ H.verts
      have hSV : SV.Nonempty := let ⟨v, hv⟩ := hne; ⟨v, Finset.mem_filter.mpr ⟨mem_univ v, hv⟩⟩
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image SV pos hSV
      have hv₀_verts : v₀ ∈ H.verts := (Finset.mem_filter.mp hv₀_mem).2
      have hin_empty : H.inNeighborSet v₀ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro u hu
        have hu_verts : u ∈ H.verts := H.head_vert hu
        have hpos_le : pos v₀ ≤ pos u :=
          hv₀_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_verts⟩)
        have hu_adj : (baseTournamentSum k l).Adj u v₀ := H.adj_sub hu
        rcases u with a₁ | (b₁ | c₁) <;> rcases v₀ with a₂ | (b₂ | c₂) <;>
          try first | exact hnoB _ hu_verts | exact hnoB _ hv₀_verts | exact hu_adj
        · rw [baseTournamentSum_adj_inl_inl, Fin.lt_def] at hu_adj
          dsimp [pos] at hpos_le; omega
        · have ha : a₁.val < l := a₁.isLt; dsimp [pos] at hpos_le; omega
        · rw [baseTournamentSum_adj_inr_inr_inr_inr, Fin.lt_def] at hu_adj
          dsimp [pos] at hpos_le; omega
      have hin0 : H.inDegree v₀ = 0 := by rw [Subgraph.inDegree_def, hin_empty, Set.ncard_empty]
      exact (H.minSemidegree_le_inDegree hv₀_verts).trans (hin0 ▸ Nat.zero_le l)

/-- Equivalence between `Fin l ⊕ (Fin (k * (2 * k * l - 1)) ⊕ Fin (2 * k * l - 1))` and
`Fin ((k + 1) * (2 * k * l - 1) + l)`. -/
def baseTournamentEquiv (k l : ℕ) :
    Fin l ⊕ (Fin (k * (2 * k * l - 1)) ⊕ Fin (2 * k * l - 1)) ≃
      Fin ((k + 1) * (2 * k * l - 1) + l) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by ring)))

/-- Definitional unfolding of `baseTournamentEquiv`. -/
lemma baseTournamentEquiv_def (k l : ℕ) :
    baseTournamentEquiv k l =
      ((Equiv.refl _).sumCongr finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by ring))) :=
  rfl

@[simp] theorem baseTournamentEquiv_apply_inl_val (k l : ℕ) (a : Fin l) :
    (baseTournamentEquiv k l (.inl a)).val = a.val := by
  simp [baseTournamentEquiv_def]

@[simp] theorem baseTournamentEquiv_apply_inr_inl_val (k l : ℕ) (b : Fin (k * (2 * k * l - 1))) :
    (baseTournamentEquiv k l (.inr (.inl b))).val = l + b.val := by
  simp [baseTournamentEquiv_def]

@[simp] theorem baseTournamentEquiv_apply_inr_inr_val (k l : ℕ) (c : Fin (2 * k * l - 1)) :
    (baseTournamentEquiv k l (.inr (.inr c))).val = l + k * (2 * k * l - 1) + c.val := by
  simp [baseTournamentEquiv_def, Nat.add_assoc]

/-- Base tournament `T₀` on `Fin ((k + 1) * (2 * k * l - 1) + l)` obtained by transporting
`baseTournamentSum k l` along `baseTournamentEquiv k l`. -/
def baseTournament (k l : ℕ) : Digraph (Fin ((k + 1) * (2 * k * l - 1) + l)) where
  Adj u v :=
    (baseTournamentSum k l).Adj ((baseTournamentEquiv k l).symm u)
      ((baseTournamentEquiv k l).symm v)

/-- Definitional unfolding of `baseTournament`. -/
lemma baseTournament_def (k l : ℕ) :
    baseTournament k l =
      ⟨fun u v ↦ (baseTournamentSum k l).Adj ((baseTournamentEquiv k l).symm u)
        ((baseTournamentEquiv k l).symm v)⟩ := rfl

/-- Adjacency characterization for `baseTournament`. -/
@[simp, grind =] theorem baseTournament_adj (k l : ℕ)
    (u v : Fin ((k + 1) * (2 * k * l - 1) + l)) :
    (baseTournament k l).Adj u v ↔
      (baseTournamentSum k l).Adj ((baseTournamentEquiv k l).symm u)
        ((baseTournamentEquiv k l).symm v) := .rfl

private def baseTournamentIso (k l : ℕ) :
    (baseTournamentSum k l).Iso (baseTournament k l) where
  toEquiv := baseTournamentEquiv k l
  map_rel_iff' := by intro u v; simp [baseTournament_adj]

private def Subgraph.comapIso {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) : D₁.Subgraph where
  verts := φ ⁻¹' H.verts
  Adj u v := H.Adj (φ u) (φ v)
  adj_sub h := φ.map_rel_iff.mp (H.adj_sub h)
  head_vert h := H.head_vert h
  tail_vert h := H.tail_vert h

private lemma Subgraph.comapIso_minSemidegree {U V : Type*} {D₁ : Digraph U} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (H : D₂.Subgraph) :
    (Subgraph.comapIso φ H).minSemidegree = H.minSemidegree := by
  have hdeg_img : ∀ (f₁ : U → ℕ) (f₂ : V → ℕ), (∀ u, f₁ u = f₂ (φ u)) →
      f₁ '' (Subgraph.comapIso φ H).verts = f₂ '' H.verts := by
    intro f₁ f₂ hf; ext n; simp only [Set.mem_image]
    exact ⟨fun ⟨u, hu, hn⟩ ↦ ⟨φ u, hu, (hf u).symm.trans hn⟩,
      fun ⟨v, hv, hn⟩ ↦ ⟨φ.symm v, by simpa [Subgraph.comapIso] using hv,
        by rw [hf, φ.apply_symm_apply]; exact hn⟩⟩
  have hnb : ∀ (s₁ : U → Set U) (s₂ : V → Set V),
      (∀ u x, x ∈ s₁ u ↔ φ x ∈ s₂ (φ u)) → ∀ u, (s₁ u).ncard = (s₂ (φ u)).ncard := by
    intro s₁ s₂ hs u
    rw [← Set.ncard_image_of_injective (s₁ u) φ.injective]; congr 1; ext w
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ hEq ▸ (hs u v).mp hv,
      fun hw ↦ ⟨φ.symm w, (hs u _).mpr (by simpa using hw), φ.apply_symm_apply w⟩⟩
  have hout : ∀ u : U, (Subgraph.comapIso φ H).outDegree u = H.outDegree (φ u) := fun u ↦ by
    rw [Subgraph.outDegree_def, Subgraph.outDegree_def]
    exact hnb _ _ (fun _ _ ↦ .rfl) u
  have hin : ∀ u : U, (Subgraph.comapIso φ H).inDegree u = H.inDegree (φ u) := fun u ↦ by
    rw [Subgraph.inDegree_def, Subgraph.inDegree_def]
    exact hnb _ _ (fun _ _ ↦ .rfl) u
  rw [Subgraph.minSemidegree_def, Subgraph.minSemidegree_def,
    Subgraph.minOutDegree_def, Subgraph.minOutDegree_def,
    Subgraph.minInDegree_def, Subgraph.minInDegree_def,
    hdeg_img _ _ hout, hdeg_img _ _ hin]

/-- `baseTournament k l` is a tournament for all `k, l : ℕ`. -/
theorem isTournament_baseTournament (k l : ℕ) : (baseTournament k l).IsTournament :=
  (baseTournamentIso k l).isTournament_iff.mp (isTournament_baseTournamentSum k l)

/-- For `0 < k` and `0 < l`, the minimum outdegree of `baseTournament k l` equals
`2 * k * l - 1`. -/
theorem minOutDegree_baseTournament {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (baseTournament k l).minOutDegree = 2 * k * l - 1 := by
  rw [(baseTournamentIso k l).minOutDegree_eq]
  exact minOutDegree_baseTournamentSum hk hl

/-- For `0 < k` and `0 < l`, every subdigraph `H` of `baseTournament k l` has
`H.minSemidegree ≤ l`. -/
theorem Subgraph.minSemidegree_le_of_baseTournament {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (H : (baseTournament k l).Subgraph) : H.minSemidegree ≤ l := by
  rw [← Subgraph.comapIso_minSemidegree (baseTournamentIso k l) H]
  exact subgraph_minSemidegree_le_baseTournamentSum hk hl _

end BaseTournament

/-! ### 2. Extended Tournaments and Subgraph Semidegree Bounds -/

section ExtendedTournament

/-- Adjoin `m` transitive source vertices (`Fin m`) beating all vertices of `D` and beating each
other downward (`j < i` gives arc `i → j`). -/
def addSources (m : ℕ) {V : Type*} (D : Digraph V) : Digraph (Fin m ⊕ V) where
  Adj x y := match x, y with
    | .inl i, .inl j => j < i
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr u, .inr v => D.Adj u v

/-- Definitional unfolding of `addSources`. -/
lemma addSources_def (m : ℕ) {V : Type*} (D : Digraph V) :
    addSources m D =
      ⟨fun x y ↦ match x, y with
        | .inl i, .inl j => j < i
        | .inl _, .inr _ => True
        | .inr _, .inl _ => False
        | .inr u, .inr v => D.Adj u v⟩ := rfl

@[simp, grind =] theorem addSources_adj_inl_inl (m : ℕ) {V : Type*} (D : Digraph V)
    (i j : Fin m) : (addSources m D).Adj (.inl i) (.inl j) ↔ j < i := .rfl
@[simp, grind =] theorem addSources_adj_inl_inr (m : ℕ) {V : Type*} (D : Digraph V)
    (i : Fin m) (v : V) : (addSources m D).Adj (.inl i) (.inr v) ↔ True := .rfl
@[simp, grind =] theorem addSources_adj_inr_inl (m : ℕ) {V : Type*} (D : Digraph V)
    (v : V) (i : Fin m) : (addSources m D).Adj (.inr v) (.inl i) ↔ False := .rfl
@[simp, grind =] theorem addSources_adj_inr_inr (m : ℕ) {V : Type*} (D : Digraph V)
    (u v : V) : (addSources m D).Adj (.inr u) (.inr v) ↔ D.Adj u v := .rfl

/-- Adjoining `m` transitive source vertices to a tournament produces a tournament. -/
theorem IsTournament.addSources {m : ℕ} {V : Type*} {D : Digraph V} (hD : D.IsTournament) :
    (addSources m D).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
  · rcases x with i | v
    · simp
    · simpa using hD.isLoopless.not_adj_self v
  · rcases x with i₁ | v₁ <;> rcases y with i₂ | v₂ <;> simp
    · have hne' := Fin.val_ne_of_ne fun h ↦ hne (congrArg Sum.inl h)
      simp only [Fin.lt_def]; omega
    · have hne' : v₁ ≠ v₂ := fun h ↦ hne (congrArg Sum.inr h)
      simpa using hD.adj_iff_not_adj hne'

/-- When `D.minOutDegree ≤ Fintype.card V` on a finite nonempty vertex type `V`, adjoining `m`
transitive source vertices preserves `minOutDegree`. -/
theorem minOutDegree_addSources {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} {D : Digraph V}
    (hle : D.minOutDegree ≤ Fintype.card V) :
    (addSources m D).minOutDegree = D.minOutDegree := by
  have : Nonempty (Fin m ⊕ V) := ⟨.inr (Classical.arbitrary V)⟩
  have hout_inr : ∀ v : V, (addSources m D).outDegree (.inr v) = D.outDegree v := fun v ↦ by
    rw [outDegree_def, outDegree_def,
      ← Set.ncard_image_of_injective (D.outNeighborSet v) (Sum.inr_injective (α := Fin m))]
    congr 1; ext x; rcases x with i | w <;> simp [Set.mem_image]
  have hout_inl : ∀ i : Fin m, D.minOutDegree ≤ (addSources m D).outDegree (.inl i) := by
    intro i; rw [outDegree_def]
    have hsub : Sum.inr '' (Set.univ : Set V) ⊆ (addSources m D).outNeighborSet (.inl i) := by
      rintro _ ⟨v, -, rfl⟩; simp
    calc
      D.minOutDegree ≤ Fintype.card V := hle
      _ = (Set.univ : Set V).ncard := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = (Sum.inr '' (Set.univ : Set V)).ncard :=
        (Set.ncard_image_of_injective _ Sum.inr_injective).symm
      _ ≤ ((addSources m D).outNeighborSet (.inl i)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨v₀, hv₀⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  rw [← minOutDegree_def] at hv₀
  refine le_antisymm ?_ ?_
  · rw [← hv₀, ← hout_inr v₀]
    exact (addSources m D).minOutDegree_le (.inr v₀)
  · rw [le_minOutDegree_iff]
    rintro (i | v)
    · exact hout_inl i
    · rw [hout_inr v]; exact D.minOutDegree_le v

/-- Every subdigraph `H` of `addSources m D` either has `H.minSemidegree = 0` or matches the
`minSemidegree` of a subdigraph `H₀ : D.Subgraph`. -/
theorem Subgraph.minSemidegree_addSources_le {V : Type*} {m l : ℕ} {D : Digraph V}
    (hD : ∀ H₀ : D.Subgraph, H₀.minSemidegree ≤ l)
    (H : (addSources m D).Subgraph) : H.minSemidegree ≤ l := by
  classical
  let Sm : Finset (Fin m) := Finset.univ.filter fun i ↦ Sum.inl i ∈ H.verts
  by_cases hSm : Sm.Nonempty
  · let i₀ := Sm.max' hSm
    have hi₀_mem : Sum.inl i₀ ∈ H.verts := (Finset.mem_filter.mp (Sm.max'_mem hSm)).2
    have hin_empty : H.inNeighborSet (.inl i₀) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      have hu_verts : u ∈ H.verts := H.head_vert hu
      have hu_adj : (addSources m D).Adj u (.inl i₀) := H.adj_sub hu
      rcases u with j | v
      · have hlt : i₀ < j := by simpa only [addSources_adj_inl_inl] using hu_adj
        have hj : j ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu_verts⟩
        exact (not_lt_of_ge (Sm.le_max' j hj) hlt).elim
      · exact hu_adj
    have hin0 : H.inDegree (.inl i₀) = 0 := by
      rw [Subgraph.inDegree_def, hin_empty, Set.ncard_empty]
    exact (H.minSemidegree_le_inDegree hi₀_mem).trans (hin0 ▸ Nat.zero_le l)
  · rw [Finset.not_nonempty_iff_eq_empty] at hSm
    have hno_m : ∀ i : Fin m, Sum.inl i ∉ H.verts := fun i hi ↦ by
      have hmem : i ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hSm] at hmem; exact Finset.notMem_empty i hmem
    let H₀ : D.Subgraph :=
      { verts := Sum.inr ⁻¹' H.verts
        Adj := fun u v ↦ H.Adj (.inr u) (.inr v)
        adj_sub := fun h ↦ by simpa using H.adj_sub h
        head_vert := fun h ↦ H.head_vert h
        tail_vert := fun h ↦ H.tail_vert h }
    have hnb : ∀ (s₀ : Set V) (s : Set (Fin m ⊕ V)),
        (∀ i, Sum.inl i ∉ s) → (∀ w, w ∈ s₀ ↔ Sum.inr w ∈ s) → s₀.ncard = s.ncard := by
      intro s₀ s hni hs
      rw [← Set.ncard_image_of_injective s₀ (Sum.inr_injective (α := Fin m))]
      congr 1; ext x; rcases x with i | w
      · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
        exact hni i
      · simp [hs w, Set.mem_image]
    have hout : ∀ v : V, H₀.outDegree v = H.outDegree (.inr v) := fun v ↦ by
      rw [Subgraph.outDegree_def, Subgraph.outDegree_def]
      exact hnb _ _ (fun i h ↦ hno_m i (H.tail_vert h)) (fun _ ↦ .rfl)
    have hin : ∀ v : V, H₀.inDegree v = H.inDegree (.inr v) := fun v ↦ by
      rw [Subgraph.inDegree_def, Subgraph.inDegree_def]
      exact hnb _ _ (fun i h ↦ hno_m i (H.head_vert h)) (fun _ ↦ .rfl)
    have himg : ∀ (f : Fin m ⊕ V → ℕ) (f₀ : V → ℕ), (∀ v, f₀ v = f (.inr v)) →
        f '' H.verts = f₀ '' H₀.verts := by
      intro f f₀ hf; ext n; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, hn⟩ ↦ match x, hx with
          | .inl i, hx => (hno_m i hx).elim
          | .inr v, hx => ⟨v, hx, (hf v).symm ▸ hn⟩,
        fun ⟨v, hv, hn⟩ ↦ ⟨.inr v, hv, (hf v).symm.trans hn⟩⟩
    rw [Subgraph.minSemidegree_def, Subgraph.minOutDegree_def, Subgraph.minInDegree_def,
      himg _ _ hout, himg _ _ hin, ← Subgraph.minOutDegree_def, ← Subgraph.minInDegree_def,
      ← Subgraph.minSemidegree_def]
    exact hD H₀

/-- Equivalence between `Fin (n - n₀) ⊕ Fin n₀` (`n₀ = (k + 1) * (2 * k * l - 1) + l`) and
`Fin n` when `n₀ ≤ n`. -/
def extendedEquiv (k l n : ℕ) (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    Fin (n - ((k + 1) * (2 * k * l - 1) + l)) ⊕ Fin ((k + 1) * (2 * k * l - 1) + l) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hn))

/-- Definitional unfolding of `extendedEquiv`. -/
lemma extendedEquiv_def (k l n : ℕ) (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    extendedEquiv k l n hn = finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hn)) := rfl

@[simp] theorem extendedEquiv_apply_inl_val (k l n : ℕ)
    (hn : (k + 1) * (2 * k * l - 1) + l ≤ n)
    (i : Fin (n - ((k + 1) * (2 * k * l - 1) + l))) :
    (extendedEquiv k l n hn (.inl i)).val = i.val := by
  simp [extendedEquiv_def]

@[simp] theorem extendedEquiv_apply_inr_val (k l n : ℕ)
    (hn : (k + 1) * (2 * k * l - 1) + l ≤ n)
    (x : Fin ((k + 1) * (2 * k * l - 1) + l)) :
    (extendedEquiv k l n hn (.inr x)).val =
      n - ((k + 1) * (2 * k * l - 1) + l) + x.val := by
  simp [extendedEquiv_def]

/-- Extended tournament `T` on `Fin n` (`n ≥ n₀ = (k + 1) * (2 * k * l - 1) + l`), obtained by
adjoining `n - n₀` transitive source vertices in front of `baseTournament k l`. -/
def extendedTournament (k l n : ℕ) (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    Digraph (Fin n) where
  Adj u v :=
    (addSources (n - ((k + 1) * (2 * k * l - 1) + l)) (baseTournament k l)).Adj
      ((extendedEquiv k l n hn).symm u) ((extendedEquiv k l n hn).symm v)

/-- Definitional unfolding of `extendedTournament`. -/
lemma extendedTournament_def (k l n : ℕ) (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    extendedTournament k l n hn =
      ⟨fun u v ↦
        (addSources (n - ((k + 1) * (2 * k * l - 1) + l)) (baseTournament k l)).Adj
          ((extendedEquiv k l n hn).symm u) ((extendedEquiv k l n hn).symm v)⟩ := rfl

/-- Adjacency characterization for `extendedTournament`. -/
@[simp, grind =] theorem extendedTournament_adj (k l n : ℕ)
    (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) (u v : Fin n) :
    (extendedTournament k l n hn).Adj u v ↔
      (addSources (n - ((k + 1) * (2 * k * l - 1) + l)) (baseTournament k l)).Adj
        ((extendedEquiv k l n hn).symm u) ((extendedEquiv k l n hn).symm v) := .rfl

private def extendedTournamentIso (k l n : ℕ) (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    (addSources (n - ((k + 1) * (2 * k * l - 1) + l)) (baseTournament k l)).Iso
      (extendedTournament k l n hn) where
  toEquiv := extendedEquiv k l n hn
  map_rel_iff' := by intro u v; simp [extendedTournament_adj]

/-- For every `0 < k`, `0 < l`, `d = 2 * k * l - 1`, and `n ≥ (k + 1) * d + l`, there exists an
`n`-vertex tournament `T` with `T.minOutDegree = d` such that every subdigraph `H : T.Subgraph`
satisfies `H.minSemidegree ≤ l`. -/
theorem exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le
    {k l n : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hn : (k + 1) * (2 * k * l - 1) + l ≤ n) :
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      T.minOutDegree = 2 * k * l - 1 ∧
      ∀ H : T.Subgraph, H.minSemidegree ≤ l := by
  let n₀ := (k + 1) * (2 * k * l - 1) + l
  let T := extendedTournament k l n hn
  have hT_iso := extendedTournamentIso k l n hn
  have hn₀_pos : 0 < n₀ := by dsimp [n₀]; omega
  have : Nonempty (Fin n₀) := ⟨⟨0, hn₀_pos⟩⟩
  have hle_card : (baseTournament k l).minOutDegree ≤ Fintype.card (Fin n₀) := by
    rw [minOutDegree_baseTournament hk hl, Fintype.card_fin]
    dsimp [n₀]; nlinarith [d_pos_of_pos hk hl]
  refine ⟨T, ?_, ?_, ?_⟩
  · exact hT_iso.isTournament_iff.mp (IsTournament.addSources (isTournament_baseTournament k l))
  · rw [hT_iso.minOutDegree_eq, minOutDegree_addSources hle_card]
    exact minOutDegree_baseTournament hk hl
  · intro H
    rw [← Subgraph.comapIso_minSemidegree hT_iso H]
    exact Subgraph.minSemidegree_addSources_le
      (Subgraph.minSemidegree_le_of_baseTournament hk hl) _

/-- Under the sharp upper bound `(n : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * (d : ℝ)`
(for `0 < k`, `0 < l`, `d = 2 * k * l - 1`, and `(k + 1) * d + l ≤ n`), there exists an
`n`-vertex tournament `T` with `T.minOutDegree = d`, `∀ H : T.Subgraph, H.minSemidegree ≤ l`, and
`(l : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (((d : ℝ) * ((d : ℝ) + 1)) / (2 * (n : ℝ)))`. -/
theorem exists_isTournament_minOutDegree_eq_and_le_ratio_bound
    {k l n : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hn : (k + 1) * (2 * k * l - 1) + l ≤ n)
    (hn_upper :
      (n : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * ((2 * k * l - 1 : ℕ) : ℝ)) :
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      T.minOutDegree = 2 * k * l - 1 ∧
      (∀ H : T.Subgraph, H.minSemidegree ≤ l) ∧
      (l : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) *
        ((((2 * k * l - 1 : ℕ) : ℝ) * (((2 * k * l - 1 : ℕ) : ℝ) + 1)) / (2 * (n : ℝ))) := by
  obtain ⟨T, hT, hmin, hsub⟩ :=
    exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le hk hl hn
  refine ⟨T, hT, hmin, hsub, ?_⟩
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl
  have h2kl : 2 * k * l = 2 * (k * l) := by ring
  have hd1 : ((2 * k * l - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) * (l : ℝ) := by
    have : (2 * k * l - 1) + 1 = 2 * k * l := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hd_pos : 0 < 2 * k * l - 1 := d_pos_of_pos hk hl
    have hn0 : 0 < n := by nlinarith
    exact_mod_cast hn0
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hfactor :
      (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) *
        ((((2 * k * l - 1 : ℕ) : ℝ) * (((2 * k * l - 1 : ℕ) : ℝ) + 1)) / (2 * (n : ℝ))) =
      ((1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * ((2 * k * l - 1 : ℕ) : ℝ)) * (l : ℝ) /
        (n : ℝ) := by
    rw [hd1]; field_simp
  rw [hfactor, le_div_iff₀ hn_pos]
  calc
    (l : ℝ) * (n : ℝ) = (n : ℝ) * (l : ℝ) := mul_comm _ _
    _ ≤ ((1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * ((2 * k * l - 1 : ℕ) : ℝ)) * (l : ℝ) :=
      mul_le_mul_of_nonneg_right hn_upper (Nat.cast_nonneg l)

/-- For every `0 < k` and `0 < l`, the base tournament on
`n₀ = (k + 1) * (2 * k * l - 1) + l` vertices has `T.minOutDegree = 2 * k * l - 1`, satisfies
`H.minSemidegree ≤ l` for every subdigraph `H`, and satisfies the ratio inequality at `n = n₀`.
-/
theorem exists_isTournament_minOutDegree_eq_and_le_ratio_bound_base
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ T : Digraph (Fin ((k + 1) * (2 * k * l - 1) + l)),
      T.IsTournament ∧
      T.minOutDegree = 2 * k * l - 1 ∧
      (∀ H : T.Subgraph, H.minSemidegree ≤ l) ∧
      (l : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) *
        ((((2 * k * l - 1 : ℕ) : ℝ) * (((2 * k * l - 1 : ℕ) : ℝ) + 1)) /
          (2 * (((k + 1) * (2 * k * l - 1) + l : ℕ) : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl
  have h2kl : 2 * k * l = 2 * (k * l) := by ring
  have hkld : k * l ≤ 2 * k * l - 1 := by omega
  have hkld_r : (k : ℝ) * (l : ℝ) ≤ ((2 * k * l - 1 : ℕ) : ℝ) := by exact_mod_cast hkld
  have hn_upper :
      (((k + 1) * (2 * k * l - 1) + l : ℕ) : ℝ) ≤
        (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * ((2 * k * l - 1 : ℕ) : ℝ) := by
    push_cast
    have hid :
        (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) * (k : ℝ) * ((2 * k * l - 1 : ℕ) : ℝ) -
          (((k : ℝ) + 1) * ((2 * k * l - 1 : ℕ) : ℝ) + (l : ℝ)) =
        (((2 * k * l - 1 : ℕ) : ℝ) - (k : ℝ) * (l : ℝ)) / (k : ℝ) := by
      field_simp; ring
    linarith [div_nonneg (sub_nonneg.mpr hkld_r) hk_pos.le]
  exact exists_isTournament_minOutDegree_eq_and_le_ratio_bound hk hl le_rfl hn_upper

end ExtendedTournament

/-! ### 3. Erratum Disproof for Universal Ratio Bound -/

section Erratum

/-- Refutation of the universal ratio inequality
`l ≤ (1 + (k + 1) / k^2) * d * (d + 1) / (2 * n)` across all `n ≥ (k + 1) * d + l`: fails
already at `k = 1`, `l = 1`, `n = 4` (where `n₀ = 3 ≤ 4`, `d = 1`, LHS `= 1`, RHS `= 3 / 4`). -/
theorem not_forall_ge_construction_ratio_bound :
    ¬ (∀ k l n : ℕ, 0 < k → 0 < l → (k + 1) * (2 * k * l - 1) + l ≤ n →
      (l : ℝ) ≤ (1 + ((k : ℝ) + 1) / (k : ℝ) ^ 2) *
        ((((2 * k * l - 1 : ℕ) : ℝ) * (((2 * k * l - 1 : ℕ) : ℝ) + 1)) / (2 * (n : ℝ)))) := by
  intro h
  have h4 := h 1 1 4 (by decide) (by decide) (by decide)
  norm_num at h4

end Erratum

/-! ### 4. `l = 1` Specialization and `√(2n) - 2` Witness -/

section LOneSpecialization

/-- For every `0 < k` and `n ≥ (k + 1) * (2 * k - 1) + 1`, there exists an `n`-vertex tournament
`T` with `T.minOutDegree = 2 * k - 1` such that every subdigraph `H : T.Subgraph` has
`H.minSemidegree ≤ 1`. -/
theorem exists_isTournament_minSemidegree_le_one {k n : ℕ} (hk : 0 < k)
    (hn : (k + 1) * (2 * k - 1) + 1 ≤ n) :
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      T.minOutDegree = 2 * k - 1 ∧
      ∀ H : T.Subgraph, H.minSemidegree ≤ 1 := by
  simpa only [mul_one] using
    exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le hk Nat.one_pos
      (by simpa only [mul_one] using hn)

/-- At `n = (k + 1) * (2 * k - 1) + 1` (`0 < k`), there exists an `n`-vertex tournament `T`
satisfying `Real.sqrt (2 * (n : ℝ)) - 2 < (T.minOutDegree : ℝ)` while
`∀ H : T.Subgraph, H.minSemidegree ≤ 1`. -/
theorem exists_isTournament_sqrt_sub_two_lt_minOutDegree_minSemidegree_le_one {k : ℕ} (hk : 0 < k) :
    let n := (k + 1) * (2 * k - 1) + 1
    ∃ T : Digraph (Fin n),
      T.IsTournament ∧
      Real.sqrt (2 * (n : ℝ)) - 2 < (T.minOutDegree : ℝ) ∧
      ∀ H : T.Subgraph, H.minSemidegree ≤ 1 := by
  intro n
  obtain ⟨T, hT, hmin, hsub⟩ := exists_isTournament_minSemidegree_le_one hk (le_refl n)
  refine ⟨T, hT, ?_, hsub⟩
  have hn_eq : n = 2 * k ^ 2 + k := by
    dsimp [n]; have hk1 : 1 ≤ 2 * k := by omega
    zify [hk1]; ring
  have h2n_lt : 2 * (n : ℝ) < (2 * (k : ℝ) + 1) ^ 2 := by
    have : 2 * n < (2 * k + 1) ^ 2 := by rw [hn_eq]; nlinarith
    exact_mod_cast this
  have hsqrt_lt : Real.sqrt (2 * (n : ℝ)) < 2 * (k : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by positivity) h2n_lt
  have hmin_r : (T.minOutDegree : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [hmin]; have hk1 : 1 ≤ 2 * k := by omega
    zify [hk1]
  linarith

end LOneSpecialization

/-! ### 5. Rational Dense Tournament Bound -/

section DenseConstruction

/-- For every rational `α` with `0 < α ≤ 1 / 4` and every `N : ℕ`, there exist `n ≥ N` (`0 < n`),
`l`, `d`, and an `n`-vertex tournament `T` with `T.minOutDegree = d = (α - 1 / n) * n` and
`H.minSemidegree / n ≤ l / n = α / (2 * (⌊1 / α⌋ - 2)) ≤ α / (2 * (1 / α - 3))`
`≤ α^2 * (1 + 12 * α) / 2` for every `H : T.Subgraph`. -/
theorem exists_isTournament_dense_rational_bound {α : ℚ} (hα_pos : 0 < α) (hα_le : α ≤ 1 / 4)
    (N : ℕ) :
    ∃ (n l d : ℕ) (T : Digraph (Fin n)),
      N ≤ n ∧ 0 < n ∧
      T.IsTournament ∧
      T.minOutDegree = d ∧
      (d : ℝ) = ((α : ℝ) - 1 / (n : ℝ)) * (n : ℝ) ∧
      (∀ H : T.Subgraph, (H.minSemidegree : ℝ) / (n : ℝ) ≤ (l : ℝ) / (n : ℝ)) ∧
      (l : ℝ) / (n : ℝ) = (α : ℝ) / (2 * ((Nat.floor ((1 : ℝ) / (α : ℝ)) : ℝ) - 2)) ∧
      (α : ℝ) / (2 * ((Nat.floor ((1 : ℝ) / (α : ℝ)) : ℝ) - 2)) ≤
        (α : ℝ) / (2 * (1 / (α : ℝ) - 3)) ∧
      (α : ℝ) / (2 * (1 / (α : ℝ) - 3)) ≤ (α : ℝ) ^ 2 * (1 + 12 * (α : ℝ)) / 2 := by
  let p : ℕ := α.num.natAbs; let q : ℕ := α.den
  have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα_pos
  have hp_eq : (p : ℤ) = α.num := Int.natAbs_of_nonneg hnum_pos.le
  have hp_pos : 0 < p := Int.natAbs_pos.mpr hnum_pos.ne'; have hq_pos : 0 < q := α.pos
  have hα_q : α = (p : ℚ) / (q : ℚ) := by
    have := (Rat.num_div_den α).symm; rwa [← hp_eq] at this
  have hα_r : (α : ℝ) = (p : ℝ) / (q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (Rat.cast (K := ℝ)) hα_q
  have h4p_le_q : 4 * p ≤ q := by
    have hq_le : (p : ℚ) / (q : ℚ) ≤ 1 / 4 := hα_q ▸ hα_le
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hq_pos) (by norm_num)] at hq_le
    exact_mod_cast (by linarith : (4 * p : ℚ) ≤ (q : ℚ))
  have h4_le_div : 4 ≤ q / p := (Nat.le_div_iff_mul_le hp_pos).mpr h4p_le_q
  let k : ℕ := q / p - 2
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hk_add2 : k + 2 = q / p := by dsimp [k]; omega
  let l : ℕ := p * (N + 1)
  let n : ℕ := 2 * k * q * (N + 1)
  let d : ℕ := 2 * k * l - 1
  have hl_pos : 0 < l := Nat.mul_pos hp_pos (Nat.succ_pos N)
  have hn_pos : 0 < n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hk_pos) hq_pos) (Nat.succ_pos N)
  have hN_le_n : N ≤ n := by
    have hmul : N + 1 ≤ n := by
      simpa [n] using Nat.mul_le_mul_right (N + 1) (by nlinarith : 1 ≤ 2 * k * q)
    omega
  have hn_constr : (k + 1) * d + l ≤ n := by
    have hkp_le_q : (k + 2) * p ≤ q := hk_add2 ▸ Nat.div_mul_le_self q p
    have hcoeff : (2 * k * (k + 1) + 1) * p ≤ 2 * k * q := calc
      (2 * k * (k + 1) + 1) * p ≤ (2 * k * (k + 1) + 2 * k) * p :=
        Nat.mul_le_mul_right p (by omega)
      _ = 2 * k * ((k + 2) * p) := by ring
      _ ≤ 2 * k * q := Nat.mul_le_mul_left (2 * k) hkp_le_q
    calc
      (k + 1) * d + l ≤ (k + 1) * (2 * k * l) + l :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (k + 1) (Nat.sub_le _ _)) l
      _ = ((2 * k * (k + 1) + 1) * p) * (N + 1) := by dsimp [l]; ring
      _ ≤ (2 * k * q) * (N + 1) := Nat.mul_le_mul_right (N + 1) hcoeff
  obtain ⟨T, hT_tour, hT_min, hT_sub⟩ :=
    exists_isTournament_minOutDegree_eq_and_forall_subgraph_minSemidegree_le hk_pos hl_pos hn_constr
  have hfloor : Nat.floor ((1 : ℝ) / (α : ℝ)) = q / p := by
    rw [hα_r, one_div_div, Nat.floor_eq_iff (by positivity)]
    have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    refine ⟨(le_div_iff₀ hp_r).mpr (by exact_mod_cast Nat.div_mul_le_self q p),
      (div_lt_iff₀ hp_r).mpr (by
        have := Nat.div_add_mod q p; have hmod := Nat.mod_lt q hp_pos
        exact_mod_cast (by nlinarith : q < (q / p + 1) * p))⟩
  have hαr_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα_pos
  have hαr_le : (α : ℝ) ≤ 1 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hα_le
  have hfloor_sub : (Nat.floor ((1 : ℝ) / (α : ℝ)) : ℝ) - 2 = (k : ℝ) := by
    rw [hfloor, ← hk_add2]; push_cast; ring
  have h1α_sub3_pos : (0 : ℝ) < 1 / (α : ℝ) - 3 := by
    have h4 : (4 : ℝ) ≤ 1 / (α : ℝ) := (le_div_iff₀ hαr_pos).mpr (by linarith)
    linarith
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hq_r_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
  have hk_r_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
  refine ⟨n, l, d, T, hN_le_n, hn_pos, hT_tour, hT_min, ?_, ?_, ?_, ?_, ?_⟩
  · have hd1 : 1 ≤ 2 * k * l := Nat.mul_pos (Nat.mul_pos (by decide) hk_pos) hl_pos
    have hd_r : (d : ℝ) = 2 * (k : ℝ) * (l : ℝ) - 1 := by dsimp [d]; zify [hd1]
    rw [hd_r, hα_r]; dsimp [l, n]; push_cast; field_simp
  · intro H; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hT_sub H)) hn_r_pos.le
  · rw [hfloor_sub, hα_r]; dsimp [l, n]; push_cast; field_simp
  · rw [hfloor_sub]
    have hlt_floor := Nat.lt_floor_add_one ((1 : ℝ) / (α : ℝ))
    rw [hfloor, ← hk_add2] at hlt_floor
    have hle_denom : 2 * (1 / (α : ℝ) - 3) ≤ 2 * (k : ℝ) := by push_cast at hlt_floor; linarith
    exact div_le_div_of_nonneg_left hαr_pos.le (by positivity) hle_denom
  · have h13_pos : (0 : ℝ) < 1 - 3 * (α : ℝ) := by linarith
    have hid_lhs : (α : ℝ) / (2 * (1 / (α : ℝ) - 3)) =
        (α : ℝ) ^ 2 / (2 * (1 - 3 * (α : ℝ))) := by field_simp
    rw [hid_lhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff :
        (α : ℝ) ^ 2 * (1 + 12 * (α : ℝ)) * (2 * (1 - 3 * (α : ℝ))) - (α : ℝ) ^ 2 * 2 =
        18 * (α : ℝ) ^ 3 * (1 - 4 * (α : ℝ)) := by ring
    have hnonneg : (0 : ℝ) ≤ 18 * (α : ℝ) ^ 3 * (1 - 4 * (α : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hαr_pos.le 3)) (by linarith)
    linarith

end DenseConstruction

end Papers.arxiv_2408_06015
