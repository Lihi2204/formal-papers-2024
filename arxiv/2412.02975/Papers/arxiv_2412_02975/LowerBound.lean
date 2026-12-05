module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.Params
public import Papers.arxiv_2412_02975.Reduction
public import Papers.arxiv_2412_02975.Combinatorics
public import Papers.arxiv_2412_02975.IndistDecomp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Autoregressive Communication & Multi-Layer Transformer Lower Bounds (`arXiv:2412.02975`, §1 & §4)

This module completes the proof of the main lower bounds of Chen–Peng–Wu (`arXiv:2412.02975`):

- **Lemma 4.5** (`lem_main`): inductive construction of indistinguishable decompositions
  `(R_{≥ ℓ}, Z_{< ℓ})` for all `ℓ ∈ [2 : L]`.
- **Lemma 4.4** (`lemma_id_exists`): existence of the required decomposition at `ℓ = L`.
- **Theorem 4.1** (`thm_main_cc`): no deterministic `L`-epoch `B`-bit autoregressive communication
  protocol solves `L-FuncComp` (proved for all `L ≥ 1, B ≥ 1`).
- **Theorem 1.1** (`thm_main`, `thm_main_uniform_task`, `thm_main_all_L`, `thm_main_real`):
  unconditional lower bound against `L`-layer decoder-only Transformers whenever
  `Hdp ≤ n^(2^(-4L))` and `32 L^2 8^L ≤ log₂ n` (i.e., `L ≤ O(log log n)`).
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Lemma 4.5 (`lem:main`): Inductive Construction of Indistinguishable Decompositions -/

/-- **Main Lemma 4.5** (`lem:main`): For any `L ≥ 2, B ≥ 1`, any `L`-epoch `B`-bit autoregressive
communication protocol `proto`, and any `ℓ ∈ [2 : L]`, there exists an indistinguishable
decomposition `(R_{≥ ℓ}, Z_{< ℓ})` with `|Z_k| = x_k` (`0 ≤ k ≤ ℓ - 1`),
`|A_L| ⋯ |A_ℓ| ≤ |R_{≥ ℓ}| * Δ_ℓ` (`eq:inductive-hypothesis1`), and
`Θ_{ℓ-1} ≤ |ℐ_{ℓ-1}(Z_{< ℓ})|` (`eq:inductive-hypothesis2`). -/
theorem lem_main {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B (by omega) hB).tokenCount
      (SeqCompParams.canonical L B (by omega) hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B (by omega) hB).N (L - 1)))) :
    ∀ ℓ : ℕ, (hℓ2 : 2 ≤ ℓ) → (hℓL : ℓ ≤ L) →
      ∃ (R : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) ℓ))
        (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) →
          Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1)),
        (∀ i : {i : Fin (L + 2) // i.val ≤ ℓ}, 1 ≤ i.1.val →
          (Z i).card = paramX L B (i.1.val - 1)) ∧
        IsIndistinguishableDecomp proto ℓ R Z ∧
        Fintype.card (HighAssign (SeqCompParams.canonical L B (by omega) hB) ℓ) ≤
          R.card * paramDelta L B ℓ ∧
        paramTheta L B (ℓ - 1) ≤
          (partialCompImage (SeqCompParams.canonical L B (by omega) hB)
            hℓ2 hℓL Z).card := by
  classical
  let P := SeqCompParams.canonical L B (by omega) hB
  let Nprod := ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j
  have hQcard : Fintype.card P.Query = Nprod := by
    rw [P.card_query_eq]
    dsimp only [Nprod]
    refine Finset.prod_bij (fun r _ ↦ r.val + 1) ?_ ?_ ?_ ?_
    · intro r _; rw [Finset.mem_Icc]; omega
    · intro r₁ _ r₂ _ h; exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro r _; rfl
  intro ℓ hℓ2 hℓL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ2
  induction k with
  | zero =>
    -- ==================== BASE CASE `ℓ = 2` (§4.2.1) ====================
    have h0lt : 0 < L + 2 := Nat.zero_lt_succ _
    have h1lt : 1 < L + 2 := by clear * - hL; omega
    have h2lt : 2 < L + 2 := by clear * - hL; omega
    have hx₀_lt_m : paramX L B 0 < paramM L B := paramX_zero_lt_paramM hL hB
    let Z₀ : Finset (Fin (paramM L B)) :=
      (Finset.range (paramX L B 0)).attach.image fun t ↦
        ⟨t.1, lt_trans (Finset.mem_range.mp t.2) hx₀_lt_m⟩
    have hZ₀_card : Z₀.card = paramX L B 0 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b h; exact Subtype.ext (congrArg Fin.val h)
    let mkInput1 (w : P.Query) (z₁ : Fin (paramM L B) → Fin (paramM L B)) : P.FullInput :=
      fun k ↦
        if hk0 : k.val = 0 then
          cast (congrArg P.PlayerInput (Fin.ext hk0.symm : (⟨0, h0lt⟩ : Fin (L + 2)) = k)) w
        else if hk2 : k.val = 2 then
          cast (congrArg P.PlayerInput (Fin.ext hk2.symm : (⟨2, h2lt⟩ : Fin (L + 2)) = k)) z₁
        else Classical.arbitrary (P.PlayerInput k)
    let f1 : (Fin (paramM L B) → Fin (paramM L B)) →
        (P.Query → Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool) :=
      fun z₁ w ↦ proto.transcript (mkInput1 w z₁) ⟨0, by omega⟩ ⟨0, h0lt⟩ ⟨2, h2lt⟩
        (Fin.lt_def.mpr (by dsimp only; omega))
    have hcod1 : Fintype.card (P.Query → Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool) =
        2 ^ (2 * B * Nprod) := by
      have htc0 : P.tokenCount ⟨0, h0lt⟩ = 1 := rfl
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        hQcard, htc0, mul_one, ← pow_mul]
    obtain ⟨ψ₁, hψ₁⟩ := exists_fiber_card_ge
      (Finset.univ : Finset (Fin (paramM L B) → Fin (paramM L B))) f1 (by rw [hcod1]; positivity)
    set S : Finset (Fin (paramM L B) → Fin (paramM L B)) :=
      Finset.univ.filter fun z₁ ↦ f1 z₁ = ψ₁
    have hS_bound : (paramM L B) ^ (paramM L B) ≤ S.card * 2 ^ (2 * B * Nprod) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcod1] at hψ₁
      exact hψ₁
    obtain ⟨Z₁, hZ₁S, hZ₁card, hZ₁cov⟩ := lem_initial hL hB Z₀ hZ₀_card S hS_bound
    have hZ₁_ne : Z₁.Nonempty :=
      Finset.card_pos.mp (by rw [hZ₁card]; exact paramX_pos (by omega) hB 1)
    obtain ⟨z₁₀, hz₁₀⟩ := hZ₁_ne
    let Z : (i : {i : Fin (L + 2) // i.val ≤ 2}) → Finset (P.PlayerInput i.1) :=
      fun ⟨i, hi⟩ ↦
        if h0 : i.val = 0 then
          cast (congrArg (fun k ↦ Finset (P.PlayerInput k))
            (Fin.ext h0.symm : (⟨0, h0lt⟩ : Fin (L + 2)) = i)) Finset.univ
        else if h1 : i.val = 1 then
          cast (congrArg (fun k ↦ Finset (P.PlayerInput k))
            (Fin.ext h1.symm : (⟨1, h1lt⟩ : Fin (L + 2)) = i)) Z₀
        else
          cast (congrArg (fun k ↦ Finset (P.PlayerInput k))
            (Fin.ext (by dsimp only; omega) : (⟨2, h2lt⟩ : Fin (L + 2)) = i)) Z₁
    have hZ_0 : Z ⟨⟨0, h0lt⟩, Nat.zero_le 2⟩ = Finset.univ := by
      simp only [Z, ↓reduceDIte]; exact cast_eq _ _
    have hZ_1 : Z ⟨⟨1, h1lt⟩, by norm_num⟩ = Z₀ := by
      simp only [Z, one_ne_zero, ↓reduceDIte]; exact cast_eq _ _
    have hZ_2 : Z ⟨⟨2, h2lt⟩, le_rfl⟩ = Z₁ := by
      simp only [Z, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]; exact cast_eq _ _
    have hZ_card : ∀ i : {i : Fin (L + 2) // i.val ≤ 2}, 1 ≤ i.1.val →
        (Z i).card = paramX L B (i.1.val - 1) := by
      intro ⟨i, hi⟩ hi1
      dsimp only at hi1
      by_cases h1 : i.val = 1
      · have hieq : (⟨i, hi⟩ : {i : Fin (L + 2) // i.val ≤ 2}) = ⟨⟨1, h1lt⟩, by norm_num⟩ :=
          Subtype.ext (Fin.ext h1)
        rw [hieq, hZ_1]; exact hZ₀_card
      · have hi2 : i.val = 2 := by omega
        have hieq : (⟨i, hi⟩ : {i : Fin (L + 2) // i.val ≤ 2}) = ⟨⟨2, h2lt⟩, le_rfl⟩ :=
          Subtype.ext (Fin.ext hi2)
        rw [hieq, hZ_2]; exact hZ₁card
    let mkLo2 (w : P.Query) (z₀ : Fin (paramM L B))
        (z₁ : Fin (paramM L B) → Fin (paramM L B)) : LowAssign P 2 :=
      fun ⟨i, hi⟩ ↦
        if h0 : i.val = 0 then
          cast (congrArg P.PlayerInput (Fin.ext h0.symm : (⟨0, h0lt⟩ : Fin (L + 2)) = i)) w
        else if h1 : i.val = 1 then
          cast (congrArg P.PlayerInput (Fin.ext h1.symm : (⟨1, h1lt⟩ : Fin (L + 2)) = i)) z₀
        else
          cast (congrArg P.PlayerInput
            (Fin.ext (by dsimp only; omega) : (⟨2, h2lt⟩ : Fin (L + 2)) = i)) z₁
    have htr10 : ∀ (lo : LowAssign P 2) (hi : HighAssign P 2),
        lo ⟨⟨2, h2lt⟩, le_rfl⟩ ∈ Z₁ →
        proto.transcript (glueAssign P 2 lo hi) ⟨0, by omega⟩ ⟨0, h0lt⟩ ⟨2, h2lt⟩
          (Fin.lt_def.mpr (by dsimp only; omega)) = ψ₁ (lo ⟨⟨0, h0lt⟩, Nat.zero_le 2⟩) := by
      intro lo hi hz₁
      let w₀ : P.Query := lo ⟨⟨0, h0lt⟩, Nat.zero_le 2⟩
      let z₁ : Fin (paramM L B) → Fin (paramM L B) := lo ⟨⟨2, h2lt⟩, le_rfl⟩
      have hz₁S : z₁ ∈ S := hZ₁S hz₁
      have hψ : f1 z₁ w₀ = ψ₁ w₀ := congrFun (Finset.mem_filter.mp hz₁S).2 w₀
      change proto.transcript (glueAssign P 2 lo hi) ⟨0, by omega⟩ ⟨0, h0lt⟩ ⟨2, h2lt⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) = ψ₁ w₀
      rw [← hψ]
      dsimp only [f1]
      rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
      simp only [AutoregressiveProtocol.state_zero]
      have h0 : glueAssign P 2 lo hi ⟨0, h0lt⟩ = mkInput1 w₀ z₁ ⟨0, h0lt⟩ := by
        rw [glueAssign_of_le P 2 lo hi (Nat.zero_le 2)]
        simp only [mkInput1, ↓reduceDIte]; exact (cast_eq _ _).symm
      have h2 : glueAssign P 2 lo hi ⟨2, h2lt⟩ = mkInput1 w₀ z₁ ⟨2, h2lt⟩ := by
        rw [glueAssign_of_le P 2 lo hi le_rfl]
        simp only [mkInput1, OfNat.ofNat_ne_zero, ↓reduceDIte]; exact (cast_eq _ _).symm
      rw [h0, h2]
    let wDef : P.Query := fun r ↦ ⟨0, P.hnStep r⟩
    let g1 (hi : HighAssign P 2) :
        {j : Fin (L + 2) // 2 < j.val} → P.Query →
          (Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool) :=
      fun j w ↦ proto.transcript (glueAssign P 2 (mkLo2 w ⟨0, paramM_pos (by omega) hB⟩ z₁₀) hi)
        ⟨0, by omega⟩ ⟨0, h0lt⟩ j.1 (by rw [Fin.lt_def]; dsimp only; omega)
    have hcard_j2 : Fintype.card {j : Fin (L + 2) // 2 < j.val} ≤ L := by
      rw [Fintype.card_subtype]
      have hinj : Finset.univ.filter (fun j : Fin (L + 2) ↦ 2 < j.val) ⊆
          (Finset.Ico 3 (L + 2)).attach.image fun x ↦
            ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ := by
        intro j hj; rw [Finset.mem_image]
        exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, j.isLt⟩⟩,
          Finset.mem_univ _, Fin.ext rfl⟩
      have hle1 : (Finset.univ.filter (fun j : Fin (L + 2) ↦ 2 < j.val)).card ≤
          (Finset.Ico 3 (L + 2)).attach.card :=
        le_trans (Finset.card_le_card hinj) Finset.card_image_le
      rw [Finset.card_attach, Nat.card_Ico] at hle1
      omega
    have hcod_g1 : Fintype.card ({j : Fin (L + 2) // 2 < j.val} → P.Query →
        (Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool)) ≤ 2 ^ (2 * B * L * Nprod) := by
      have htc0 : P.tokenCount ⟨0, h0lt⟩ = 1 := rfl
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hQcard, htc0, mul_one,
        ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc 2 * B * Nprod * Fintype.card {j : Fin (L + 2) // 2 < j.val}
          ≤ 2 * B * Nprod * L := Nat.mul_le_mul_left _ hcard_j2
        _ = 2 * B * L * Nprod := by ring
    obtain ⟨φ₁, hφ₁⟩ := exists_fiber_card_ge (Finset.univ : Finset (HighAssign P 2)) g1
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity)
    set C₁ : Finset (HighAssign P 2) := Finset.univ.filter fun hi ↦ g1 hi = φ₁
    let g2 (hi : HighAssign P 2) :
        {j : Fin (L + 2) // 2 < j.val} → Z₀ → P.Query →
          (Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool) :=
      fun j z₀ w ↦ proto.transcript (glueAssign P 2 (mkLo2 w z₀.1 z₁₀) hi)
        ⟨1, by omega⟩ ⟨0, h0lt⟩ j.1 (by rw [Fin.lt_def]; dsimp only; omega)
    have hcod_g2 : Fintype.card ({j : Fin (L + 2) // 2 < j.val} → Z₀ → P.Query →
        (Fin (2 * B * P.tokenCount ⟨0, h0lt⟩) → Bool)) ≤
        2 ^ (2 * B * L * paramX L B 0 * Nprod) := by
      have htc0 : P.tokenCount ⟨0, h0lt⟩ = 1 := rfl
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        hQcard, hZ₀_card, htc0, mul_one, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc 2 * B * Nprod * paramX L B 0 * Fintype.card {j : Fin (L + 2) // 2 < j.val}
          ≤ 2 * B * Nprod * paramX L B 0 * L := Nat.mul_le_mul_left _ hcard_j2
        _ = 2 * B * L * paramX L B 0 * Nprod := by ring
    obtain ⟨φ₂, hφ₂⟩ := exists_fiber_card_ge C₁ g2
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity)
    set C₂ : Finset (HighAssign P 2) := C₁.filter fun hi ↦ g2 hi = φ₂
    let Dom3 := {j : Fin (L + 2) // 2 < j.val} × Fin 2 × Z₁ × Z₀
    have : DecidableEq Dom3 := Classical.decEq Dom3
    let g3 (hi : HighAssign P 2) : Dom3 → (Fin (2 * B * P.tokenCount ⟨1, h1lt⟩) → Bool) :=
      fun ⟨j, ℓ', z₁, z₀⟩ ↦
        proto.transcript
          (glueAssign P 2 (mkLo2 wDef z₀.1 z₁.1) hi)
          ⟨ℓ'.val, by omega⟩ ⟨1, h1lt⟩ j.1 (by rw [Fin.lt_def]; dsimp only; omega)
    have hcod_g3 : Fintype.card (Dom3 → (Fin (2 * B * P.tokenCount ⟨1, h1lt⟩) → Bool)) ≤
        2 ^ (2 * B * L * paramX L B 0 * Nprod) := by
      have htc1 : P.tokenCount ⟨1, h1lt⟩ = 1 := rfl
      simp only [Dom3, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_coe, hZ₀_card, hZ₁card, htc1, mul_one, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h2x1 := two_mul_x1_le_prod_nStep hL hB
      calc 2 * B * (Fintype.card {j : Fin (L + 2) // 2 < j.val} *
            (2 * (paramX L B 1 * paramX L B 0)))
          ≤ 2 * B * (L * (2 * (paramX L B 1 * paramX L B 0))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard_j2)
        _ = 2 * B * L * paramX L B 0 * (2 * paramX L B 1) := by ring
        _ ≤ 2 * B * L * paramX L B 0 * Nprod := Nat.mul_le_mul_left _ h2x1
    obtain ⟨φ₃, hφ₃⟩ := exists_fiber_card_ge C₂ g3
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity)
    set C₃ : Finset (HighAssign P 2) := C₂.filter fun hi ↦ g3 hi = φ₃
    let g4 (hi : HighAssign P 2) :
        {j : Fin (L + 2) // 2 < j.val} → Fin 2 → Z₁ →
          (Fin (2 * B * P.tokenCount ⟨2, h2lt⟩) → Bool) :=
      fun j ℓ' z₁ ↦
        proto.transcript
          (glueAssign P 2
            (mkLo2 wDef ⟨0, paramM_pos (by omega) hB⟩ z₁.1) hi)
          ⟨ℓ'.val, by omega⟩ ⟨2, h2lt⟩ j.1 (by rw [Fin.lt_def]; dsimp only; omega)
    have hcod_g4 : Fintype.card ({j : Fin (L + 2) // 2 < j.val} → Fin 2 → Z₁ →
        (Fin (2 * B * P.tokenCount ⟨2, h2lt⟩) → Bool)) ≤
        2 ^ (2 * B * L * paramX L B 0 * Nprod) := by
      have htc2 : P.tokenCount ⟨2, h2lt⟩ = paramM L B := rfl
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe,
        hZ₁card, htc2, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h2mx1 := two_mul_m_x1_le_x0_prod_nStep hL hB
      calc 2 * B * paramM L B * paramX L B 1 * 2 * Fintype.card {j : Fin (L + 2) // 2 < j.val}
          ≤ 2 * B * paramM L B * paramX L B 1 * 2 * L := Nat.mul_le_mul_left _ hcard_j2
        _ = 2 * B * L * (2 * paramM L B * paramX L B 1) := by ring
        _ ≤ 2 * B * L * (paramX L B 0 * Nprod) := Nat.mul_le_mul_left _ h2mx1
        _ = 2 * B * L * paramX L B 0 * Nprod := by ring
    obtain ⟨φ₄, hφ₄⟩ := exists_fiber_card_ge C₃ g4
      (by simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity)
    set C₄ : Finset (HighAssign P 2) := C₃.filter fun hi ↦ g4 hi = φ₄
    refine ⟨C₄, Z, hZ_card, ?_, ?_, ?_⟩
    · rw [isIndistinguishableDecomp_iff]
      refine ⟨hZ_0, fun lo hlo α hα β hβ j hj i hi hij ℓ' hℓ' ↦ ?_⟩
      rw [Fintype.mem_piFinset] at hlo
      have hα₃ : α ∈ C₃ := (Finset.mem_filter.mp hα).1
      have hα₂ : α ∈ C₂ := (Finset.mem_filter.mp hα₃).1
      have hα₁ : α ∈ C₁ := (Finset.mem_filter.mp hα₂).1
      have hβ₃ : β ∈ C₃ := (Finset.mem_filter.mp hβ).1
      have hβ₂ : β ∈ C₂ := (Finset.mem_filter.mp hβ₃).1
      have hβ₁ : β ∈ C₁ := (Finset.mem_filter.mp hβ₂).1
      let wLo : P.Query := lo ⟨⟨0, h0lt⟩, Nat.zero_le 2⟩
      let z₀Lo : Fin (paramM L B) := lo ⟨⟨1, h1lt⟩, by norm_num⟩
      let z₁Lo : Fin (paramM L B) → Fin (paramM L B) := lo ⟨⟨2, h2lt⟩, le_rfl⟩
      have hlo1 : z₀Lo ∈ Z₀ := by
        have h := hlo ⟨⟨1, h1lt⟩, by norm_num⟩; rw [hZ_1] at h; exact h
      have hlo2 : z₁Lo ∈ Z₁ := by
        have h := hlo ⟨⟨2, h2lt⟩, le_rfl⟩; rw [hZ_2] at h; exact h
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, h0lt⟩ := Fin.ext hi0; subst hi_eq
        by_cases hℓ'0 : ℓ'.val = 0
        · have hℓ'_eq : ℓ' = ⟨0, by clear * - hL; omega⟩ := Fin.ext hℓ'0; subst hℓ'_eq
          have h1 : ∀ γ ∈ C₁,
              proto.transcript (glueAssign P 2 lo γ) ⟨0, by clear * - hL; omega⟩ ⟨0, h0lt⟩ j hij =
                φ₁ ⟨j, hj⟩ wLo := by
            intro γ hγ
            have hg := congrFun (congrFun (Finset.mem_filter.mp hγ).2 ⟨j, hj⟩) wLo
            rw [← hg]
            dsimp only [g1]
            rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
            simp only [AutoregressiveProtocol.state_zero]
            rw [glueAssign_of_le P 2 lo γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                glueAssign_of_le P 2 _ γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                glueAssign_of_gt P 2 lo γ hj, glueAssign_of_gt P 2 _ γ hj]
            simp only [mkLo2, ↓reduceDIte]; rfl
          rw [h1 α hα₁, h1 β hβ₁]
        · have hℓ'_eq : ℓ' = ⟨1, by clear * - hL; omega⟩ := Fin.ext (by dsimp only; omega)
          subst hℓ'_eq
          have h2 : ∀ γ ∈ C₂,
              proto.transcript (glueAssign P 2 lo γ) ⟨1, by clear * - hL; omega⟩ ⟨0, h0lt⟩ j hij =
                φ₂ ⟨j, hj⟩ ⟨z₀Lo, hlo1⟩ wLo := by
            intro γ hγ
            have hg := congrFun (congrFun (congrFun (Finset.mem_filter.mp hγ).2 ⟨j, hj⟩)
              ⟨z₀Lo, hlo1⟩) wLo
            rw [← hg]
            dsimp only [g2]
            rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
            let xA := glueAssign P 2 lo γ
            let xB := glueAssign P 2 (mkLo2 wLo z₀Lo z₁₀) γ
            have hst_j : proto.state xA 1 (by omega) j = proto.state xB 1 (by omega) j := by
              refine proto.state_eq_of_eq_ge 1 (by omega) j fun k hk ↦ ?_
              have hk2 : 2 < k.val := lt_of_lt_of_le hj (Fin.le_def.mp hk)
              dsimp only [xA, xB]
              rw [glueAssign_of_gt P 2 _ γ hk2, glueAssign_of_gt P 2 _ γ hk2]
            have hst_0 : proto.state xA 1 (by omega) ⟨0, h0lt⟩ =
                proto.state xB 1 (by omega) ⟨0, h0lt⟩ := by
              rw [AutoregressiveProtocol.state_succ, AutoregressiveProtocol.state_succ]
              refine Prod.ext ?_ ?_
              · simp only [AutoregressiveProtocol.state_zero, xA, xB]
                rw [glueAssign_of_le P 2 lo γ (Nat.zero_le 2),
                    glueAssign_of_le P 2 _ γ (Nat.zero_le 2)]
                simp only [mkLo2, ↓reduceDIte]; rfl
              · funext ⟨t, ht⟩
                dsimp only
                by_cases ht1 : t.val = 1
                · have ht_eq : t = ⟨1, h1lt⟩ := Fin.ext ht1; subst ht_eq
                  rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
                  simp only [AutoregressiveProtocol.state_zero, xA, xB]
                  rw [glueAssign_of_le P 2 lo γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                      glueAssign_of_le P 2 _ γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                      glueAssign_of_le P 2 lo γ (k := ⟨1, h1lt⟩) (by norm_num),
                      glueAssign_of_le P 2 _ γ (k := ⟨1, h1lt⟩) (by norm_num)]
                  simp only [mkLo2, one_ne_zero, ↓reduceDIte]
                  rfl
                · by_cases ht2 : t.val = 2
                  · have ht_eq : t = ⟨2, h2lt⟩ := Fin.ext ht2; subst ht_eq
                    dsimp only [xA, xB]
                    rw [htr10 lo γ hlo2, htr10 _ γ (by
                      simp only [mkLo2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]
                      exact hz₁₀)]
                    simp only [mkLo2, ↓reduceDIte]; rfl
                  · have htgt : 2 < t.val := by
                      rw [Fin.lt_def] at ht; dsimp only at ht; omega
                    rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
                    simp only [AutoregressiveProtocol.state_zero, xA, xB]
                    rw [glueAssign_of_le P 2 lo γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                        glueAssign_of_le P 2 _ γ (k := ⟨0, h0lt⟩) (Nat.zero_le 2),
                        glueAssign_of_gt P 2 lo γ htgt, glueAssign_of_gt P 2 _ γ htgt]
                    simp only [mkLo2, ↓reduceDIte]; rfl
            rw [hst_0, hst_j]
          rw [h2 α hα₂, h2 β hβ₂]
      · by_cases hi1 : i.val = 1
        · have hi_eq : i = ⟨1, h1lt⟩ := Fin.ext hi1; subst hi_eq
          have h3 : ∀ γ ∈ C₃,
              proto.transcript (glueAssign P 2 lo γ) ℓ' ⟨1, h1lt⟩ j hij =
                φ₃ (⟨j, hj⟩, ⟨ℓ'.val, hℓ'⟩, ⟨z₁Lo, hlo2⟩, ⟨z₀Lo, hlo1⟩) := by
            intro γ hγ
            have hg := congrFun (Finset.mem_filter.mp hγ).2
              (⟨j, hj⟩, ⟨ℓ'.val, hℓ'⟩, ⟨z₁Lo, hlo2⟩, ⟨z₀Lo, hlo1⟩)
            rw [← hg]
            dsimp only [g3]
            refine proto.transcript_eq_of_eq_ge ℓ' ⟨1, h1lt⟩ j hij fun k hk ↦ ?_
            have hk1 : 1 ≤ k.val := Fin.le_def.mp hk
            by_cases hk2 : k.val ≤ 2
            · rw [glueAssign_of_le P 2 lo γ hk2, glueAssign_of_le P 2 _ γ hk2]
              by_cases hke1 : k.val = 1
              · have hk_eq : k = ⟨1, h1lt⟩ := Fin.ext hke1; subst hk_eq
                simp only [mkLo2, one_ne_zero, ↓reduceDIte]; rfl
              · have hk_eq : k = ⟨2, h2lt⟩ := Fin.ext (by dsimp only; omega); subst hk_eq
                simp only [mkLo2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]; rfl
            · rw [glueAssign_of_gt P 2 lo γ (by omega), glueAssign_of_gt P 2 _ γ (by omega)]
          rw [h3 α hα₃, h3 β hβ₃]
        · have hi_eq : i = ⟨2, h2lt⟩ := Fin.ext (by dsimp only; omega); subst hi_eq
          have h4 : ∀ γ ∈ C₄,
              proto.transcript (glueAssign P 2 lo γ) ℓ' ⟨2, h2lt⟩ j hij =
                φ₄ ⟨j, hj⟩ ⟨ℓ'.val, hℓ'⟩ ⟨z₁Lo, hlo2⟩ := by
            intro γ hγ
            have hg := congrFun (congrFun (congrFun (Finset.mem_filter.mp hγ).2 ⟨j, hj⟩)
              ⟨ℓ'.val, hℓ'⟩) ⟨z₁Lo, hlo2⟩
            rw [← hg]
            dsimp only [g4]
            refine proto.transcript_eq_of_eq_ge ℓ' ⟨2, h2lt⟩ j hij fun k hk ↦ ?_
            have hk2 : 2 ≤ k.val := Fin.le_def.mp hk
            by_cases hke2 : k.val = 2
            · have hk_eq : k = ⟨2, h2lt⟩ := Fin.ext hke2; subst hk_eq
              rw [glueAssign_of_le P 2 lo γ le_rfl, glueAssign_of_le P 2 _ γ le_rfl]
              simp only [mkLo2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]; rfl
            · rw [glueAssign_of_gt P 2 lo γ (by omega), glueAssign_of_gt P 2 _ γ (by omega)]
          rw [h4 α hα, h4 β hβ]
    · have hx₀_pos : 1 ≤ paramX L B 0 := paramX_pos (by omega) hB 0
      have h1 : Fintype.card (HighAssign P 2) ≤
          C₁.card * 2 ^ (2 * B * L * paramX L B 0 * Nprod) := by
        have hle1 : 2 ^ (2 * B * L * Nprod) ≤ 2 ^ (2 * B * L * paramX L B 0 * Nprod) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc 2 * B * L * Nprod = 2 * B * L * 1 * Nprod := by ring
            _ ≤ 2 * B * L * paramX L B 0 * Nprod :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx₀_pos)
        calc Fintype.card (HighAssign P 2)
            = (Finset.univ : Finset (HighAssign P 2)).card := (Finset.card_univ).symm
          _ ≤ C₁.card * Fintype.card _ := hφ₁
          _ ≤ C₁.card * 2 ^ (2 * B * L * Nprod) := Nat.mul_le_mul_left _ hcod_g1
          _ ≤ C₁.card * 2 ^ (2 * B * L * paramX L B 0 * Nprod) := Nat.mul_le_mul_left _ hle1
      have h2 : C₁.card ≤ C₂.card * 2 ^ (2 * B * L * paramX L B 0 * Nprod) :=
        le_trans hφ₂ (Nat.mul_le_mul_left _ hcod_g2)
      have h3 : C₂.card ≤ C₃.card * 2 ^ (2 * B * L * paramX L B 0 * Nprod) :=
        le_trans hφ₃ (Nat.mul_le_mul_left _ hcod_g3)
      have h4 : C₃.card ≤ C₄.card * 2 ^ (2 * B * L * paramX L B 0 * Nprod) :=
        le_trans hφ₄ (Nat.mul_le_mul_left _ hcod_g4)
      have h8BL : 8 * B * L * paramX L B 0 * Nprod ≤ deltaExp L B 2 := by
        rw [deltaExp_eq]
        simp only [Nat.reduceSub, Finset.prod_range_one]
        have hle := eight_B_L_le_four_sqrtK (L := L) (B := B) (by omega) hB
        exact Nat.mul_le_mul_right Nprod (Nat.mul_le_mul_right (paramX L B 0) hle)
      set E := 2 * B * L * paramX L B 0 * Nprod
      calc Fintype.card (HighAssign P 2)
          ≤ C₁.card * 2 ^ E := h1
        _ ≤ (C₂.card * 2 ^ E) * 2 ^ E := Nat.mul_le_mul_right _ h2
        _ ≤ ((C₃.card * 2 ^ E) * 2 ^ E) * 2 ^ E :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ ≤ (((C₄.card * 2 ^ E) * 2 ^ E) * 2 ^ E) * 2 ^ E :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4))
        _ = C₄.card * 2 ^ (4 * E) := by
            rw [mul_assoc, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add]
            congr 2; ring
        _ ≤ C₄.card * paramDelta L B 2 := by
            rw [paramDelta_eq]
            refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
            simpa [E, show 4 * (2 * B * L * paramX L B 0 * Nprod) =
              8 * B * L * paramX L B 0 * Nprod by ring] using h8BL
    · have hsub : (Z₁.biUnion fun z₁ ↦ Z₀.image z₁) ⊆ partialCompImage P (by omega) hℓL Z := by
        intro v hv
        rw [Finset.mem_biUnion] at hv
        obtain ⟨z₁, hz₁, hv₀⟩ := hv
        rw [Finset.mem_image] at hv₀
        obtain ⟨z₀, hz₀, rfl⟩ := hv₀
        let lo : LowAssign P 2 := mkLo2 wDef z₀ z₁
        have hlo_mem : lo ∈ Fintype.piFinset Z := by
          refine Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ ↦ ?_
          by_cases h0 : i.val = 0
          · have hi_eq : i = ⟨0, h0lt⟩ := Fin.ext h0; subst hi_eq
            rw [hZ_0]; exact Finset.mem_univ _
          · by_cases h1 : i.val = 1
            · have hi_eq : i = ⟨1, h1lt⟩ := Fin.ext h1; subst hi_eq
              rw [hZ_1]; simp only [lo, mkLo2, one_ne_zero, ↓reduceDIte]; exact hz₀
            · have hi_eq : i = ⟨2, h2lt⟩ := Fin.ext (by dsimp only; omega); subst hi_eq
              rw [hZ_2]
              simp only [lo, mkLo2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]
              exact hz₁
        let hiDef : HighAssign P 2 := fun j ↦ Classical.arbitrary (P.PlayerInput j.1)
        have hval : P.partialComp (glueAssign P 2 lo hiDef) (2 - 1) (by omega) = z₁ z₀ := by
          simp only [Nat.reduceSub, SeqCompParams.partialComp_one]
          rw [SeqCompParams.getFn_eq, SeqCompParams.getZ0_eq,
              glueAssign_of_le P 2 lo _ le_rfl, glueAssign_of_le P 2 lo _ (by norm_num)]
          have h02 : (0 + 2 : ℕ) ≠ 0 := by omega
          have h12 : (0 + 2 : ℕ) ≠ 1 := by omega
          simp only [lo, mkLo2, one_ne_zero, h02, h12, ↓reduceDIte]
          rfl
        have hmem := mem_partialCompImage_of_mem P (by omega) hℓL Z hlo_mem hiDef
        rwa [hval] at hmem
      exact le_trans hZ₁cov (Finset.card_le_card hsub)
  | succ k ih =>
    -- ==================== INDUCTIVE STEP `ℓ → ℓ + 1` (§4.2.2) ====================
    let ℓ := 2 + k
    have hℓ2' : 2 ≤ ℓ := by omega
    have hℓL' : ℓ < L := by omega
    have hL3 : 3 ≤ L := by omega
    obtain ⟨R, Z, hZcard, hid, hR, hI⟩ := ih (by omega) (by omega)
    let e := splitHighEquiv P hℓ2' hℓL'
    set Rpair := R.image e
    have hRpair_card : Rpair.card = R.card := Finset.card_image_of_injective R e.injective
    have hcard_split : Fintype.card (HighAssign P ℓ) =
        Fintype.card (HighAssign P (ℓ + 1)) *
          Fintype.card (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hRpair_bound : Fintype.card (HighAssign P (ℓ + 1)) *
        Fintype.card (Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) ≤
        Rpair.card * paramDelta L B ℓ := by
      rw [← hcard_split, hRpair_card]; exact hR
    have hα_pos : 0 < Fintype.card (HighAssign P (ℓ + 1)) := Fintype.card_pos
    let Iprev := partialCompImage P hℓ2' (le_of_lt hℓL') Z
    have hI_hi := card_partialCompImage_le hL hB hℓ2' (le_of_lt hℓL') Z hZcard
    obtain ⟨S₁, S₂, hrect_pair, hS₁_card, hS₂_card, hS₂_cov⟩ :=
      lem_joint_set hL3 hB hℓ2' hℓL' hα_pos Iprev hI hI_hi Rpair hRpair_bound
    have hrect : ∀ hi' ∈ S₁, ∀ b ∈ S₂, e.symm (hi', b) ∈ R := by
      intro hi' hhi' b hb
      have hmem : (hi', b) ∈ Rpair := hrect_pair (Finset.mem_product.mpr ⟨hhi', hb⟩)
      rw [Finset.mem_image] at hmem
      obtain ⟨α, hαR, hαeq⟩ := hmem
      have : α = e.symm (hi', b) := by rw [← hαeq, Equiv.symm_apply_apply]
      rwa [← this]
    have hS₂_ne : S₂.Nonempty :=
      Finset.card_pos.mp (by rw [hS₂_card]; exact paramX_pos (by omega) hB ℓ)
    obtain ⟨T, _, hT_size, hT_ind⟩ :=
      lem_size1_and_step2 hL3 hB hℓ2' hℓL' proto R Z hZcard hid S₁ S₂ hrect hS₁_card hS₂_ne
    obtain ⟨R', _, hid', hR'⟩ :=
      lem_size2_and_step3 hL3 hB hℓ2' hℓL' proto Z hid.z_zero hZcard S₂ hS₂_card T hT_size hT_ind
    let Z' := extendZ P hℓ2' hℓL' Z S₂
    have hZ'_card : ∀ i : {i : Fin (L + 2) // i.val ≤ ℓ + 1}, 1 ≤ i.1.val →
        (Z' i).card = paramX L B (i.1.val - 1) := by
      intro ⟨i, hi⟩ hi1
      by_cases hle : i.val ≤ ℓ
      · rw [show Z' ⟨i, hi⟩ = Z ⟨i, hle⟩ from extendZ_apply_le P hℓ2' hℓL' Z S₂ hi hle]
        exact hZcard ⟨i, hle⟩ hi1
      · rw [show (Z' ⟨i, hi⟩).card = S₂.card from extendZ_card_last P hℓ2' hℓL' Z S₂ hi hle]
        have hi_eq : i.val - 1 = ℓ := by dsimp only at hi1; omega
        rw [hi_eq]; exact hS₂_card
    refine ⟨R', Z', hZ'_card, hid', hR', ?_⟩
    change paramTheta L B (2 + (k + 1) - 1) ≤
      (partialCompImage P (ℓ := ℓ + 1) (by omega) hℓL Z').card
    rw [show 2 + (k + 1) - 1 = ℓ by omega,
        partialCompImage_extendZ P hℓ2' hℓL' Z hid.z_zero S₂]
    exact hS₂_cov

/-! ## Lemma 4.4 (`lemma:id-exists`), Theorem 4.1 (`thm:main-cc`), and Theorem 1.1 (`thm:main`) -/

/-- **Lemma 4.4** (`lemma:id-exists`): For `L ≥ 2, B ≥ 1` and every `L`-epoch, `B`-bit
autoregressive communication protocol `proto`, there exists an indistinguishable decomposition
`(R_{≥ L}, Z_{< L})` satisfying both conditions of Lemma 4.3 (`lemma:id-suffices`). -/
theorem lemma_id_exists {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B (by omega) hB).tokenCount
      (SeqCompParams.canonical L B (by omega) hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B (by omega) hB).N (L - 1)))) :
    ∃ (R : Finset (HighAssign (SeqCompParams.canonical L B (by omega) hB) L))
      (Z : (i : {i : Fin (L + 2) // i.val ≤ L}) →
        Finset ((SeqCompParams.canonical L B (by omega) hB).PlayerInput i.1)),
      IsIndistinguishableDecomp proto L R Z ∧
      Fintype.card (HighAssign (SeqCompParams.canonical L B (by omega) hB) L) ≤
        R.card * paramDelta L B L ∧
      paramTheta L B (L - 1) ≤
        (partialCompImage (SeqCompParams.canonical L B (by omega) hB) hL le_rfl Z).card := by
  obtain ⟨R, Z, _, hid, hR, hI⟩ := lem_main hL hB proto L hL le_rfl
  exact ⟨R, Z, hid, hR, hI⟩

/-- 1-epoch communication lower bound for `L = 1` with any `P : SeqCompParams 1` satisfying
`2^(2*B) < P.m ^ P.m`: since player `1`'s epoch-1 message to player `-1` has only `2*B` bits and is
independent of `z_0 ∈ [P.m]`, pigeonhole yields distinct `z_1, z_1' : [P.m] → [P.m]`
indistinguishable to player `-1`. -/
theorem thm_main_cc_one {B : ℕ} (P : SeqCompParams 1) (hpow : 2 ^ (2 * B) < P.m ^ P.m)
    (proto : AutoregressiveProtocol 3 1 B P.tokenCount P.PlayerInput (Fin (P.N 0))) :
    ¬ proto.Solves P.seqComp := by
  classical
  intro hsolves
  rw [AutoregressiveProtocol.solves_iff] at hsolves
  let q0 : P.PlayerInput ⟨0, by decide⟩ := fun r ↦ Fin.elim0 r
  let mkX (z₀ : Fin P.m) (z₁ : Fin P.m → Fin P.m) : P.FullInput := fun k ↦
    if h0 : k.val = 0 then
      cast (congrArg P.PlayerInput (Fin.ext h0.symm : (⟨0, by decide⟩ : Fin 3) = k)) q0
    else if h1 : k.val = 1 then
      cast (congrArg P.PlayerInput (Fin.ext h1.symm : (⟨1, by decide⟩ : Fin 3) = k)) z₀
    else
      cast (congrArg P.PlayerInput
        (Fin.ext (by dsimp only; omega) : (⟨2, by decide⟩ : Fin 3) = k)) z₁
  let msg1 (z₁ : Fin P.m → Fin P.m) : Fin (2 * B * P.tokenCount ⟨0, by decide⟩) → Bool :=
    proto.transcript (mkX ⟨0, P.hm⟩ z₁) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      (Fin.lt_def.mpr (by decide))
  have hcod : Fintype.card (Fin (2 * B * P.tokenCount ⟨0, by decide⟩) → Bool) <
      Fintype.card (Fin P.m → Fin P.m) := by
    have htc0 : P.tokenCount ⟨0, by decide⟩ = 1 := rfl
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, htc0, mul_one,
      Fintype.card_fun, Fintype.card_fin]
    exact hpow
  obtain ⟨z₁, z₁', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt msg1 hcod
  have hex : ∃ z₀ : Fin P.m, z₁ z₀ ≠ z₁' z₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨z₀, hz₀⟩ := hex
  have hst : proto.state (mkX z₀ z₁) 1 le_rfl 0 = proto.state (mkX z₀ z₁') 1 le_rfl 0 := by
    rw [AutoregressiveProtocol.state_succ, AutoregressiveProtocol.state_succ]
    refine Prod.ext (by simp only [AutoregressiveProtocol.state_zero, mkX]; rfl) ?_
    funext ⟨j, hj⟩
    dsimp only
    by_cases hj1 : j.val = 1
    · have hj_eq : j = ⟨1, by decide⟩ := Fin.ext hj1; subst hj_eq
      rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
      simp only [AutoregressiveProtocol.state_zero, mkX, Fin.val_zero, one_ne_zero, ↓reduceDIte]
    · have hj_eq : j = ⟨2, by decide⟩ := by
        have h0 := Fin.lt_def.mp hj
        have hlt := j.isLt
        simp only [Fin.val_zero] at h0
        exact Fin.ext (by dsimp only; omega)
      subst hj_eq
      have htr : ∀ f : Fin P.m → Fin P.m,
          proto.transcript (mkX z₀ f) ⟨0, by decide⟩ 0 ⟨2, by decide⟩ hj = msg1 f := by
        intro f
        dsimp only [msg1]
        rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
        simp only [AutoregressiveProtocol.state_zero, mkX, Fin.val_zero, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, ↓reduceDIte]
        rfl
      rw [htr z₁, htr z₁', heq]
  have heval : P.seqComp (mkX z₀ z₁) = P.seqComp (mkX z₀ z₁') := by
    rw [← hsolves, ← hsolves, AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq, hst]
  have hval : ∀ f : Fin P.m → Fin P.m, P.seqComp (mkX z₀ f) = f z₀ := by
    intro f
    rw [SeqCompParams.seqComp_eq_partialComp, SeqCompParams.partialComp_one,
        SeqCompParams.getFn_eq, SeqCompParams.getZ0_eq]
    have h02 : (0 + 2 : ℕ) ≠ 0 := by omega
    have h12 : (0 + 2 : ℕ) ≠ 1 := by omega
    simp only [mkX, one_ne_zero, h02, h12, ↓reduceDIte]
    rfl
  rw [hval z₁, hval z₁'] at heval
  exact hz₀ heval

/-- **Theorem 4.1** (`thm:main-cc`): For every `L ≥ 1` and `B ≥ 1`, there is no deterministic
`L`-epoch, `B`-message-bits-per-token autoregressive communication protocol solving `L-FuncComp`
with the canonical parameters `SeqCompParams.canonical L B`. -/
theorem thm_main_cc {L B : ℕ} (hL : 1 ≤ L) (hB : 1 ≤ B)
    (proto : AutoregressiveProtocol (L + 2) L B
      (SeqCompParams.canonical L B hL hB).tokenCount
      (SeqCompParams.canonical L B hL hB).PlayerInput
      (Fin ((SeqCompParams.canonical L B hL hB).N (L - 1)))) :
    ¬ proto.Solves (SeqCompParams.canonical L B hL hB).seqComp := by
  by_cases hL2 : 2 ≤ L
  · obtain ⟨R, Z, hid, hR, hI⟩ := lemma_id_exists hL2 hB proto
    exact lemma_id_suffices hL2 hB proto R Z hid hR hI
  · have hL1 : L = 1 := by omega
    subst hL1
    have hK2 : 2 * B < paramM 1 B := by
      have h1 := two_mul_B_lt_paramK (L := 1) (B := B) le_rfl hB
      have h2 : paramK 1 B ≤ paramM 1 B := by
        rw [paramM_eq]
        exact le_trans (by simp)
          (Nat.pow_le_pow_right (paramK_pos le_rfl hB)
            (show 1 ≤ (∑ u ∈ Finset.range 1, 8 ^ u) + 1 by simp))
      omega
    have hm2 : 2 ≤ paramM 1 B := by omega
    have hpow : 2 ^ (2 * B) < (paramM 1 B) ^ (paramM 1 B) := by
      calc 2 ^ (2 * B) < 2 ^ (paramM 1 B) := Nat.pow_lt_pow_right (by norm_num) hK2
        _ ≤ (paramM 1 B) ^ (paramM 1 B) := Nat.pow_le_pow_left hm2 _
    exact thm_main_cc_one (SeqCompParams.canonical 1 B le_rfl hB) hpow proto

/-- **Theorem 1.1** (`thm:main`, general position-dependent form):
For any `L ≥ 2`, `H, d, p ≥ 1`, and prompt length `n` satisfying `(H * d * p)^(2^(4*L)) ≤ n`
and `2^(32 * L^2 * 8^L) ≤ n`, no `L`-layer `p`-bit (even position-dependent) decoder-only
Transformer with `H` heads and head dimension `d` solves `L-FuncComp` with the canonical
parameters `SeqCompParams.canonical L (H * d * p)` (whose prompt length is `≤ n`). -/
theorem thm_main {L H d p f n : ℕ} (hL : 2 ≤ L) (hH : 1 ≤ H) (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hBn : (H * d * p) ^ (2 ^ (4 * L)) ≤ n) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n)
    (T : NonUniformTransformer n L H d p f)
    (E : SeqCompEncoding (SeqCompParams.canonical L (H * d * p) (by omega)
      (Nat.mul_pos (Nat.mul_pos hH hd) hp)) n H d)
    (hn0 : 0 < n) :
    ¬ NonUniformDecoderSolves
      (SeqCompParams.canonical L (H * d * p) (by omega)
        (Nat.mul_pos (Nat.mul_pos hH hd) hp)) T E hn0 := by
  intro hsolves
  have hB : 1 ≤ H * d * p := Nat.mul_pos (Nat.mul_pos hH hd) hp
  have hplen : (SeqCompParams.canonical L (H * d * p) (by omega) hB).promptLen ≤ n :=
    canonical_promptLen_le_of_bound hL hB hBn hnL
  obtain ⟨proto, hproto⟩ := lem_reduction _ hplen T E hn0 hsolves
  exact thm_main_cc (by omega) hB proto hproto

/-- **Theorem 1.1** (`thm:main`, single-task universal form across all `H, d, p`):
For every `L ≥ 1` and prompt length `n ≥ 2^(32 * L^2 * 8^L)`, there exists a **single**
`L`-sequential function composition task `P : SeqCompParams L` (depending only on `L` and `n`,
with `P.promptLen ≤ n`) such that for **every** `H, d, p ≥ 1` with `(H * d * p)^(2^(4*L)) ≤ n`
and every `f`, no `L`-layer `p`-bit (even position-dependent) decoder-only Transformer with
`H` heads and head dimension `d` solves `P`. -/
theorem thm_main_uniform_task {L n : ℕ} (hL : 1 ≤ L) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      ∀ (H d p f : ℕ), 1 ≤ H → 1 ≤ d → 1 ≤ p → (H * d * p) ^ (2 ^ (4 * L)) ≤ n →
        ∀ (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
          ¬ NonUniformDecoderSolves P T E hn0 := by
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by norm_num)) hnL
  let cand : Finset ℕ := (Finset.Icc 1 n).filter fun b ↦ b ^ (2 ^ (4 * L)) ≤ n
  have h1mem : 1 ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_Icc, one_pow]
    exact ⟨⟨le_rfl, hn1⟩, hn1⟩
  let Bmax : ℕ := cand.max' ⟨1, h1mem⟩
  have hBmax_mem : Bmax ∈ cand := Finset.max'_mem cand ⟨1, h1mem⟩
  have hBmax_ge1 : 1 ≤ Bmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp hBmax_mem).1).1
  have hBmax_pow : Bmax ^ (2 ^ (4 * L)) ≤ n := (Finset.mem_filter.mp hBmax_mem).2
  have hle_Bmax : ∀ B : ℕ, 1 ≤ B → B ^ (2 ^ (4 * L)) ≤ n → B ≤ Bmax := by
    intro B hB1 hBpow
    have hB_le_n : B ≤ n := by
      have hexp : 1 ≤ 2 ^ (4 * L) := Nat.one_le_pow _ _ (by norm_num)
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (2 ^ (4 * L)) := Nat.pow_le_pow_right hB1 hexp
        _ ≤ n := hBpow
    exact Finset.le_max' cand B (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hB1, hB_le_n⟩, hBpow⟩)
  by_cases hL2 : 2 ≤ L
  · let P := SeqCompParams.canonical L Bmax hL hBmax_ge1
    have hplen : P.promptLen ≤ n :=
      canonical_promptLen_le_of_bound hL2 hBmax_ge1 hBmax_pow hnL
    refine ⟨P, hplen, fun H d p f hH hd hp hBn T E hn0 hsolves ↦ ?_⟩
    have hB_le : H * d * p ≤ Bmax :=
      hle_Bmax (H * d * p) (Nat.mul_pos (Nat.mul_pos hH hd) hp) hBn
    obtain ⟨proto, hproto⟩ := lem_reduction P hplen T E hn0 hsolves
    exact thm_main_cc hL hBmax_ge1 (proto.padBits hB_le) (proto.solves_padBits hB_le hproto)
  · have hL1 : L = 1 := by omega
    subst hL1
    let m := 2 * Bmax + 1
    let P : SeqCompParams 1 := ⟨m, Fin.elim0, by omega, fun i ↦ Fin.elim0 i⟩
    have hplen : P.promptLen ≤ n := by
      have hp1 : P.promptLen = m + 2 := by
        rw [SeqCompParams.promptLen_eq]; simp [P]
      have hB2 : Bmax ^ 16 ≤ n := by simpa using hBmax_pow
      have h2_256 : 2 ^ 256 ≤ n := by simpa using hnL
      have hBm : m + 2 ≤ n := by
        by_cases hB1 : Bmax = 1
        · omega
        · have hBge2 : 2 ≤ Bmax := by omega
          have h2B : 2 * Bmax + 3 ≤ Bmax ^ 16 := by
            have h1 : Bmax ^ 3 ≤ Bmax ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
            have hsq : 4 ≤ Bmax * Bmax := by nlinarith
            have hcb : Bmax ^ 3 = Bmax * (Bmax * Bmax) := by ring
            have h2 : 2 * Bmax + 3 ≤ Bmax ^ 3 := by nlinarith
            omega
          omega
      omega
    refine ⟨P, hplen, fun H d p f hH hd hp hBn T E hn0 hsolves ↦ ?_⟩
    have hB_le : H * d * p ≤ Bmax :=
      hle_Bmax (H * d * p) (Nat.mul_pos (Nat.mul_pos hH hd) hp) hBn
    obtain ⟨proto, hproto⟩ := lem_reduction P hplen T E hn0 hsolves
    have hpow : 2 ^ (2 * Bmax) < m ^ m := by
      calc 2 ^ (2 * Bmax) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ m ^ m := Nat.pow_le_pow_left (by omega) m
    exact thm_main_cc_one P hpow (proto.padBits hB_le)
      (proto.solves_padBits hB_le hproto)

/-- **Theorem 1.1** (`thm:main`, unified `L ≥ 1` form):
For every `L ≥ 1` and prompt length `n` with `2^(32 * L^2 * 8^L) ≤ n`, there exists an
`L`-sequential function composition task `P : SeqCompParams L` fitting in `n` tokens
(`P.promptLen ≤ n`) such that whenever `1 ≤ H, d, p` and `(H * d * p)^(2^(4*L)) ≤ n`, no
`L`-layer `p`-bit decoder-only Transformer with `H` heads and head dimension `d` solves `P`. -/
theorem thm_main_all_L {L H d p f n : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H) (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hBn : (H * d * p) ^ (2 ^ (4 * L)) ≤ n) (hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      ∀ (T : NonUniformTransformer n L H d p f) (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
        ¬ NonUniformDecoderSolves P T E hn0 := by
  obtain ⟨P, hplen, hno⟩ := thm_main_uniform_task hL hnL
  exact ⟨P, hplen, hno H d p f hH hd hp hBn⟩

/-- **Theorem 1.1** (`thm:main`, real-exponent & `L ≤ c * log₂(log₂ n)` single-task form):
Whenever `L ≥ 1`, `n ≥ 16`, and `32 * L^2 * 8^L ≤ Real.logb 2 n`, there exists a single
`L-FuncComp` instance `P` of prompt length `≤ n` such that for all `1 ≤ H, d, p` with
`(H * d * p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) ^ (-(4 * (L : ℤ))))`, no `L`-layer `p`-bit decoder-only
Transformer with `H` heads and head dimension `d` solves `P`. -/
theorem thm_main_real {L n : ℕ} (hL : 1 ≤ L) (hn16 : 16 ≤ n)
    (hlog : (32 * L ^ 2 * 8 ^ L : ℝ) ≤ Real.logb 2 (n : ℝ)) :
    ∃ (P : SeqCompParams L), P.promptLen ≤ n ∧
      ∀ (H d p f : ℕ), 1 ≤ H → 1 ≤ d → 1 ≤ p →
        (H * d * p : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) ^ (-(4 * (L : ℤ)))) →
        ∀ (T : Transformer L H d p f) (E : SeqCompEncoding P n H d) (hn0 : 0 < n),
          ¬ DecoderSolves P T E hn0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnL : 2 ^ (32 * L ^ 2 * 8 ^ L) ≤ n := by
    have hlog' : ((32 * L ^ 2 * 8 ^ L : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      push_cast; exact hlog
    have h1 : (2 : ℝ) ^ ((32 * L ^ 2 * 8 ^ L : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog'
    rw [Real.rpow_logb (by norm_num) (by norm_num) hn_pos, Real.rpow_natCast] at h1
    exact_mod_cast h1
  obtain ⟨P, hplen, hno⟩ := thm_main_uniform_task hL hnL
  refine ⟨P, hplen, fun H d p f hH hd hp hHdp T E hn0 hsol ↦ ?_⟩
  have hBn : (H * d * p) ^ (2 ^ (4 * L)) ≤ n := by
    have hpow := Real.rpow_le_rpow (by positivity) hHdp (Nat.cast_nonneg (2 ^ (4 * L)))
    rw [← Real.rpow_mul (le_of_lt hn_pos)] at hpow
    have hexp : (2 : ℝ) ^ (-(4 * (L : ℤ))) * ((2 ^ (4 * L) : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : -(4 * (L : ℤ)) + (4 * L : ℕ) = 0 := by push_cast; ring
      rw [this, zpow_zero]
    rw [hexp, Real.rpow_one, Real.rpow_natCast] at hpow
    have hnat : (((H * d * p) ^ (2 ^ (4 * L)) : ℕ) : ℝ) ≤ (n : ℝ) := by
      simpa using hpow
    exact_mod_cast hnat
  exact hno H d p f hH hd hp hBn (T.toNonUniform n) E hn0 ((decoderSolves_iff P T E hn0).mp hsol)

end Papers.arxiv_2412_02975
end
