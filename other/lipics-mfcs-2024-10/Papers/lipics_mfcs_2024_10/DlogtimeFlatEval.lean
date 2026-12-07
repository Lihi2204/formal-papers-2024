module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.DlogtimeFlatCircuit

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of the Expanded `FO`-to-Dlogtime Circuit (`DlogtimeFlatEval`)

Provides `expWire` chunk decomposition (`binChunk_lt_two_pow`), formula evaluation lemmas
(`dlogForm_eval_expFm`), and stage-0 flat circuit evaluation supporting `foToDlogFam_computes`:
whenever `S : FOUniformSpec p F.depth F.deg` matches `F`, `F.Computes f`, and
`allowMaj = true ∨ F.IsPureAC`, `(S.foToDlogFam allowMaj).Computes f`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

theorem two_pow_slotCount_le_width {p depth deg : ℕ}
    (S : FOUniformSpec p depth deg) (n : ℕ) :
    2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) ≤ (n + 2) ^ S.expDeg := by
  dsimp only [FOUniformSpec.expDeg]
  rw [mul_assoc 2 S.slotCount S.expFm, ← mul_assoc S.slotCount S.expFm]
  exact two_pow_mult_le_pow n (S.slotCount * S.expFm)

/-- Construct a wire index `< (n + 2)^S.expDeg` from `(stage, fId, subId, v0, v1, xs)`. -/
@[expose] def expWire {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    (stage fId subId v0 v1 : ℕ) (xs : ℕ → ℕ) : ℕ :=
  let B := S.expFm * (binLen n + 2)
  packSlots (K := S.slotCount) B fun s ↦
    if s.1 = 0 then v0
    else if s.1 = 1 then v1
    else if s.1 < S.slotSub then xs (s.1 - 2)
    else if s.1 = S.slotSub then subId
    else if s.1 = S.slotF then fId
    else stage

theorem expWire_lt_pow {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    expWire S n stage fId subId v0 v1 xs < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) := by
  refine packSlots_lt (B := S.expFm * (binLen n + 2)) _ fun s ↦ ?_
  split_ifs <;> first
    | exact hB_0 | exact hB_1 | exact hB_xs _ | exact hB_s | exact hB_f | exact hB_st

theorem expWire_lt_width {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    expWire S n stage fId subId v0 v1 xs < (n + 2) ^ S.expDeg :=
  lt_of_lt_of_le (expWire_lt_pow S n hB_st hB_f hB_s hB_0 hB_1 hB_xs)
    (two_pow_slotCount_le_width S n)

theorem binChunk_expWire {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2)))
    (k : Fin S.slotCount) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) k.1 =
      if k.1 = 0 then v0
      else if k.1 = 1 then v1
      else if k.1 < S.slotSub then xs (k.1 - 2)
      else if k.1 = S.slotSub then subId
      else if k.1 = S.slotF then fId
      else stage := by
  dsimp only [expWire]
  rw [binChunk_packSlots (B := S.expFm * (binLen n + 2)) _ (fun s ↦ by
    split_ifs <;> first
      | exact hB_0 | exact hB_1 | exact hB_xs _ | exact hB_s | exact hB_f | exact hB_st)]

theorem binChunk_expWire_stage {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) S.slotStage =
      stage := by
  have hlt : S.slotStage < S.slotCount := by
    dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨S.slotStage, hlt⟩]
  simp only [FOUniformSpec.slotStage, FOUniformSpec.slotF, FOUniformSpec.slotSub]
  simp only [show 4 + S.maxFlatHeight ≠ 0 by omega, show 4 + S.maxFlatHeight ≠ 1 by omega,
    show ¬(4 + S.maxFlatHeight < 2 + S.maxFlatHeight) by omega,
    show 4 + S.maxFlatHeight ≠ 2 + S.maxFlatHeight by omega,
    show 4 + S.maxFlatHeight ≠ 3 + S.maxFlatHeight by omega, ↓reduceIte]

theorem binChunk_expWire_f {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) S.slotF = fId := by
  have hlt : S.slotF < S.slotCount := by
    dsimp [FOUniformSpec.slotF, FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨S.slotF, hlt⟩]
  simp only [FOUniformSpec.slotF, FOUniformSpec.slotSub]
  simp only [show 3 + S.maxFlatHeight ≠ 0 by omega, show 3 + S.maxFlatHeight ≠ 1 by omega,
    show ¬(3 + S.maxFlatHeight < 2 + S.maxFlatHeight) by omega,
    show 3 + S.maxFlatHeight ≠ 2 + S.maxFlatHeight by omega, ↓reduceIte]

theorem binChunk_expWire_sub {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) S.slotSub =
      subId := by
  have hlt : S.slotSub < S.slotCount := by
    dsimp [FOUniformSpec.slotSub, FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨S.slotSub, hlt⟩]
  simp only [FOUniformSpec.slotSub]
  simp only [show 2 + S.maxFlatHeight ≠ 0 by omega, show 2 + S.maxFlatHeight ≠ 1 by omega,
    show ¬(2 + S.maxFlatHeight < 2 + S.maxFlatHeight) by omega, ↓reduceIte]

theorem binChunk_expWire_0 {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) 0 = v0 := by
  have hlt : 0 < S.slotCount := by dsimp [FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨0, hlt⟩]
  rfl

theorem binChunk_expWire_1 {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2))) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) 1 = v1 := by
  have hlt : 1 < S.slotCount := by dsimp [FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨1, hlt⟩]
  rfl

theorem binChunk_expWire_x {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2)))
    {j : ℕ} (hj : j < S.maxFlatHeight) :
    binChunk (expWire S n stage fId subId v0 v1 xs) (S.expFm * (binLen n + 2)) (2 + j) = xs j := by
  have hlt : 2 + j < S.slotCount := by dsimp [FOUniformSpec.slotCount]; omega
  rw [binChunk_expWire S n hB_st hB_f hB_s hB_0 hB_1 hB_xs ⟨2 + j, hlt⟩]
  have hsub : 2 + j < S.slotSub := by dsimp [FOUniformSpec.slotSub]; omega
  simp only [hsub, ↓reduceIte, Nat.add_sub_cancel_left]
  simp only [show 2 + j ≠ 0 by omega, show 2 + j ≠ 1 by omega, ↓reduceIte]

theorem zerosIco_expWire {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hB_st : stage < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_0 : v0 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_1 : v1 < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_xs : ∀ j, xs j < 2 ^ (S.expFm * (binLen n + 2)))
    {lo hi : ℕ} (hhi : hi ≤ S.slotStage)
    (hv0 : lo ≤ 0 → 0 < hi → v0 = 0)
    (hv1 : lo ≤ 1 → 1 < hi → v1 = 0)
    (hxs : ∀ j, lo ≤ 2 + j → 2 + j < hi → 2 + j < S.slotSub → xs j = 0)
    (hsub : lo ≤ S.slotSub → S.slotSub < hi → subId = 0)
    (hf : lo ≤ S.slotF → S.slotF < hi → fId = 0) :
    FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) lo hi
      (expWire S n stage fId subId v0 v1 xs) = true := by
  have hhi_cnt : hi ≤ S.slotCount := by
    dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotCount] at hhi ⊢; omega
  dsimp only [expWire]
  rw [FOUniformSpec.zerosIco_packSlots _ _ (fun s ↦ by
    split_ifs <;> first
      | exact hB_0 | exact hB_1 | exact hB_xs _ | exact hB_s | exact hB_f | exact hB_st)
    lo hi hhi_cnt]
  intro s hlo hshi hsk
  dsimp only
  split_ifs with h0 h1 h2 h3 h4
  · exact hv0 (h0 ▸ hlo) (h0 ▸ hshi)
  · exact hv1 (h1 ▸ hlo) (h1 ▸ hshi)
  · exact hxs (s - 2) (by omega) (by omega) (by omega)
  · exact hsub (h3 ▸ hlo) (h3 ▸ hshi)
  · exact hf (h4 ▸ hlo) (h4 ▸ hshi)
  · exfalso
    dsimp only [FOUniformSpec.slotStage, FOUniformSpec.slotF, FOUniformSpec.slotSub,
      FOUniformSpec.slotCount] at hhi h2 h3 h4 hsk
    omega

theorem zerosIco_elim {B lo hi w s : ℕ} (hz : FOUniformSpec.zerosIco B lo hi w = true)
    (hs1 : lo ≤ s) (hs2 : s < hi) : binChunk w B s = 0 := by
  dsimp only [FOUniformSpec.zerosIco] at hz
  rw [decide_eq_true_eq] at hz
  exact hz s (Finset.mem_Ico.mpr ⟨hs1, hs2⟩)

theorem wire_eq_expWire_of_chunks {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n u : ℕ) (hu : u < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))))
    {stage fId subId v0 v1 : ℕ} {xs : ℕ → ℕ}
    (hst : binChunk u (S.expFm * (binLen n + 2)) S.slotStage = stage)
    (hf : binChunk u (S.expFm * (binLen n + 2)) S.slotF = fId)
    (hsub : binChunk u (S.expFm * (binLen n + 2)) S.slotSub = subId)
    (h0 : binChunk u (S.expFm * (binLen n + 2)) 0 = v0)
    (h1 : binChunk u (S.expFm * (binLen n + 2)) 1 = v1)
    (hxs : ∀ j < S.maxFlatHeight, binChunk u (S.expFm * (binLen n + 2)) (2 + j) = xs j) :
    u = expWire S n stage fId subId v0 v1 xs := by
  have hpack := packSlots_binChunk (K := S.slotCount) (S.expFm * (binLen n + 2)) u hu
  rw [← hpack]
  dsimp only [expWire]
  congr 1; funext s
  split_ifs with hs0 hs1 hs2 hs3 hs4
  · rw [hs0, h0]
  · rw [hs1, h1]
  · have hj : s.1 - 2 < S.maxFlatHeight := by
      dsimp only [FOUniformSpec.slotSub] at hs2; omega
    have := hxs (s.1 - 2) hj
    rwa [show 2 + (s.1 - 2) = s.1 by omega] at this
  · rw [hs3, hsub]
  · rw [hs4, hf]
  · have hst_eq : s.1 = S.slotStage := by
      dsimp only [FOUniformSpec.slotStage, FOUniformSpec.slotF, FOUniformSpec.slotSub,
        FOUniformSpec.slotCount] at hs2 hs3 hs4 s ⊢; omega
    rw [hst_eq, hst]

/-- Unpack `env : Fin (2 + q) → ℕ` into `(v0, v1, xs)`. -/
@[expose] def xsOfEnv (q : ℕ) (env : Fin (2 + q) → ℕ) : ℕ → ℕ :=
  fun j ↦ if _h : j < q then env ⟨q - 1 - j, by omega⟩ else 0

theorem xsOfEnv_lt {q B : ℕ} {env : Fin (2 + q) → ℕ} (henv : ∀ i, env i < 2 ^ B)
    (j : ℕ) : xsOfEnv q env j < 2 ^ B := by
  dsimp only [xsOfEnv]; split_ifs
  · exact henv _
  · exact Nat.two_pow_pos _

theorem xsOfEnv_cons {q : ℕ} (x : ℕ) (env : Fin (2 + q) → ℕ) (j : ℕ) :
    xsOfEnv (q + 1) (Fin.cons x env) j =
      if j = q then x else xsOfEnv q env j := by
  dsimp only [xsOfEnv]
  by_cases hj : j = q
  · subst j
    simp only [lt_add_iff_pos_right, Nat.zero_lt_one, ↓reduceDIte, ↓reduceIte]
    have hidx : (⟨q + 1 - 1 - q, by omega⟩ : Fin (2 + q + 1)) = 0 := by
      ext; dsimp; omega
    rw [hidx, Fin.cons_zero]
  · by_cases hjq : j < q
    · have hjq1 : j < q + 1 := by omega
      simp only [hjq1, ↓reduceDIte, hj, ↓reduceIte, hjq]
      have hidx : (⟨q + 1 - 1 - j, by omega⟩ : Fin (2 + q + 1)) =
          Fin.succ ⟨q - 1 - j, by omega⟩ := by ext; dsimp; omega
      rw [hidx, Fin.cons_succ]
    · have hjq1 : ¬(j < q + 1) := by omega
      simp [hjq1, hj, hjq]

private theorem expWire_slotLoc {p depth deg : ℕ} (S : FOUniformSpec p depth deg) (n : ℕ)
    {q : ℕ} (hq : q ≤ S.maxFlatHeight) (env : Fin (2 + q) → ℕ)
    (henv : ∀ i, env i < 2 ^ (S.expFm * (binLen n + 2)))
    {subId fId : ℕ}
    (hB_f : fId < 2 ^ (S.expFm * (binLen n + 2)))
    (hB_s : subId < 2 ^ (S.expFm * (binLen n + 2))) :
    let w := expWire S n 0 fId subId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩) (xsOfEnv q env)
    ∀ i : Fin (2 + q),
      binChunk w (S.expFm * (binLen n + 2)) (dlogSlotLoc q i).2 = env i := by
  have hB0 := henv ⟨q, by omega⟩
  have hB1 := henv ⟨q + 1, by omega⟩
  have hBxs := xsOfEnv_lt henv
  intro w i
  dsimp only [dlogSlotLoc]
  split_ifs with hi
  · rw [binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB0 hB1 hBxs (by omega)]
    dsimp only [xsOfEnv]
    have hlt : q - 1 - i.1 < q := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  · have hi_ge : q ≤ i.1 := Nat.le_of_not_lt hi
    have hi_le : i.1 = q ∨ i.1 = q + 1 := by omega
    rcases hi_le with hq0 | hq1
    · rw [show i.1 - q = 0 by omega,
        binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB0 hB1 hBxs]
      congr 1; ext; dsimp; omega
    · rw [show i.1 - q = 1 by omega,
        binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB0 hB1 hBxs]
      congr 1; ext; dsimp; omega

theorem binChunk_lt_two_pow (w B s : ℕ) : binChunk w B s < 2 ^ B :=
  Nat.mod_lt _ (Nat.two_pow_pos B)

theorem expWire_eq_zero_of_all_zero {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (n t : ℕ) (_ht : t < 2 ^ (S.expFm * (binLen n + 2))) :
    expWire S n 0 0 0 t 0 (fun _ ↦ 0) = t := by
  dsimp only [expWire, packSlots]
  have h0_lt : 0 < S.slotCount := by dsimp [FOUniformSpec.slotCount]; omega
  let z0 : Fin S.slotCount := ⟨0, h0_lt⟩
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro s _ hs
    have hne : s.1 ≠ 0 := fun h ↦ hs (Fin.ext h)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ z0) hmem

theorem rawFormula_eval_spec {p : ℕ} {F : LayeredCircuitFam p}
    (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F) (n : ℕ) :
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨0, by omega⟩).eval n ![v₀, v₁] =
      decide (v₀ < (F.circ n).width ∧ v₀ < (F.circ n).outWidth ∧ v₁ = 0)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨1, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ < p * n ∧
        (F.circ n).gate0 ⟨v₀, hv0⟩ = .input v₁)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨2, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ < p * n ∧
        (F.circ n).gate0 ⟨v₀, hv0⟩ = .not v₁)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨3, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ = 0 ∧
        (F.circ n).gate0 ⟨v₀, hv0⟩ = .const true)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨4, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ = 0 ∧
        (F.circ n).gate0 ⟨v₀, hv0⟩ = .const false)) := by
  have hw := F.hwidth n
  rcases hM with ⟨hout, hin, hnot, hct, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v₀ v₁
    simp only [FOUniformSpec.rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      rw [hout n ⟨v₀, hv0⟩]
      by_cases hv1 : v₁ = 0 <;> simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    simp only [FOUniformSpec.rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_ltPN,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      by_cases hv1 : v₁ < p * n
      · have h0 := hin n ⟨v₀, hv0⟩ ⟨v₁, hv1⟩
        simp [hv0, hv0', hv1, h0]
      · simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    simp only [FOUniformSpec.rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_ltPN,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      by_cases hv1 : v₁ < p * n
      · have h0 := hnot n ⟨v₀, hv0⟩ ⟨v₁, hv1⟩
        simp [hv0, hv0', hv1, h0]
      · simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    simp only [FOUniformSpec.rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      rw [hct n ⟨v₀, hv0⟩]
      by_cases hv1 : v₁ = 0 <;> simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    simp only [FOUniformSpec.rawFormula, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, ArithFormula.eval, ArithTerm.eval, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      by_cases hv1 : v₁ = 0
      · simp only [hv0', decide_true, hv1, Bool.true_and, ArithFormula.eval_relabel]
        have h_in : (decide (∃ x < p * n, S.gate0In.eval n
            (Fin.cons x ![v₀, 0] ∘ Fin.cases 1 (fun _ ↦ 0)) = true)) =
            decide (∃ pos < p * n, (F.circ n).gate0 ⟨v₀, hv0⟩ = .input pos) := by
          congr 1; apply propext; refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
          have hfn : (Fin.cons x ![v₀, 0] ∘ Fin.cases 1 (fun _ ↦ 0)) = ![v₀, x] := by
            funext i; fin_cases i <;> rfl
          rw [hfn, hin n ⟨v₀, hv0⟩ ⟨x, hx⟩, decide_eq_true_eq]
        have h_not : (decide (∃ x < p * n, S.gate0Not.eval n
            (Fin.cons x ![v₀, 0] ∘ Fin.cases 1 (fun _ ↦ 0)) = true)) =
            decide (∃ pos < p * n, (F.circ n).gate0 ⟨v₀, hv0⟩ = .not pos) := by
          congr 1; apply propext; refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
          have hfn : (Fin.cons x ![v₀, 0] ∘ Fin.cases 1 (fun _ ↦ 0)) = ![v₀, x] := by
            funext i; fin_cases i <;> rfl
          rw [hfn, hnot n ⟨v₀, hv0⟩ ⟨x, hx⟩, decide_eq_true_eq]
        rw [h_in, h_not, hct n ⟨v₀, hv0⟩]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, not_exists, not_and]
        constructor
        · rintro ⟨hnin, hnnot, hnct⟩
          refine ⟨hv0, trivial, ?_⟩
          rcases (F.circ n).hgate0 ⟨v₀, hv0⟩ with ⟨pos, hpos, hgk | hgk⟩ | ⟨val, hgk⟩
          · exact absurd hgk (hnin pos hpos)
          · exact absurd hgk (hnnot pos hpos)
          · cases val
            · exact hgk
            · exact absurd hgk hnct
        · rintro ⟨_, _, hcf⟩
          refine ⟨fun pos _ h ↦ by simp [hcf] at h, fun pos _ h ↦ by simp [hcf] at h,
            by simp [hcf]⟩
      · simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']

theorem rawFormula_eval_layer {p : ℕ} {F : LayeredCircuitFam p}
    (S : FOUniformSpec p F.depth F.deg) (hM : S.Matches F) (n : ℕ) (e : Fin F.depth) :
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨5 + 5 * e.1, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ = 0 ∧
        (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ = .and)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨5 + 5 * e.1 + 1, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ = 0 ∧
        (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ = .or)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨5 + 5 * e.1 + 2, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width), v₁ = 0 ∧
        (F.circ n).gateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ = .maj)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨5 + 5 * e.1 + 3, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width) (hv1 : v₁ < (F.circ n).width),
        (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ ⟨v₁, hv1⟩ = true)) ∧
    (∀ v₀ v₁ : ℕ, (S.rawFormula ⟨5 + 5 * e.1 + 4, by omega⟩).eval n ![v₀, v₁] =
      decide (∃ (hv0 : v₀ < (F.circ n).width) (hv1 : v₁ < (F.circ n).width),
        (F.circ n).edge ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ ⟨v₁, hv1⟩ = true)) := by
  have hw := F.hwidth n
  rcases hM with ⟨_, _, _, _, hand, hor, hedge⟩
  have hdiv : ∀ r < 5, (5 * e.1 + r) / 5 = e.1 ∧ (5 * e.1 + r) % 5 = r :=
    fun r hr ↦ ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v₀ v₁
    have hm : (5 * e.1) % 5 = 0 := by omega
    have hd : (⟨(5 * e.1) / 5, by omega⟩ : Fin F.depth) = e := Fin.ext (by dsimp; omega)
    have hfId : (⟨5 + 5 * e.1, by omega⟩ : Fin (5 + 5 * F.depth)) =
        ⟨5 * e.1 + 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfId]
    dsimp only [FOUniformSpec.rawFormula]
    simp only [hm, hd, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      rw [hand e n ⟨v₀, hv0⟩]
      by_cases hv1 : v₁ = 0 <;> simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    have hm := (hdiv 1 (by omega)).2
    have hd : (⟨(5 * e.1 + 1) / 5, by omega⟩ : Fin F.depth) = e := Fin.ext (by dsimp; omega)
    have hfId : (⟨5 + 5 * e.1 + 1, by omega⟩ : Fin (5 + 5 * F.depth)) =
        ⟨(5 * e.1 + 1) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfId]
    dsimp only [FOUniformSpec.rawFormula]
    simp only [hm, hd, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      rw [hor e n ⟨v₀, hv0⟩]
      by_cases hv1 : v₁ = 0 <;> simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    have hm := (hdiv 2 (by omega)).2
    have hd : (⟨(5 * e.1 + 2) / 5, by omega⟩ : Fin F.depth) = e := Fin.ext (by dsimp; omega)
    have hfId : (⟨5 + 5 * e.1 + 2, by omega⟩ : Fin (5 + 5 * F.depth)) =
        ⟨(5 * e.1 + 2) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfId]
    dsimp only [FOUniformSpec.rawFormula]
    simp only [hm, hd, ArithFormula.eval_and, eval_ltPowAdd2, eval_eqVar1Zero,
      eval_liftArith1, ArithFormula.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      rw [hand e n ⟨v₀, hv0⟩, hor e n ⟨v₀, hv0⟩]
      by_cases hv1 : v₁ = 0
      · simp only [hv0, hv0', hv1, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, true_and]
        constructor
        · rintro ⟨hna, hno⟩
          rcases (F.circ n).hgateLayer ⟨e.1, (F.hdepth n).symm ▸ e.2⟩ ⟨v₀, hv0⟩ with h | h | h
          · exact absurd h hna
          · exact absurd h hno
          · exact ⟨trivial, h⟩
        · rintro ⟨_, hmaj⟩
          refine ⟨?_, ?_⟩
          · intro h; simp [hmaj] at h
          · intro h; simp [hmaj] at h
      · simp [hv0, hv0', hv1]
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    have hm := (hdiv 3 (by omega)).2
    have hd : (⟨(5 * e.1 + 3) / 5, by omega⟩ : Fin F.depth) = e := Fin.ext (by dsimp; omega)
    have hfId : (⟨5 + 5 * e.1 + 3, by omega⟩ : Fin (5 + 5 * F.depth)) =
        ⟨(5 * e.1 + 3) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfId]
    dsimp only [FOUniformSpec.rawFormula]
    simp only [hm, hd, ArithFormula.eval_and, eval_ltPowAdd2, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      by_cases hv1 : v₁ < (F.circ n).width
      · have hv1' : v₁ < (n + 2) ^ F.deg := hw ▸ hv1
        rw [hedge e n ⟨v₀, hv0⟩ ⟨v₁, hv1⟩]
        simp [hv0, hv0', hv1, hv1']
      · have hv1' : ¬(v₁ < (n + 2) ^ F.deg) := hw ▸ hv1
        simp [hv0, hv0', hv1, hv1']
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']
  · intro v₀ v₁
    have hm := (hdiv 4 (by omega)).2
    have hd : (⟨(5 * e.1 + 4) / 5, by omega⟩ : Fin F.depth) = e := Fin.ext (by dsimp; omega)
    have hfId : (⟨5 + 5 * e.1 + 4, by omega⟩ : Fin (5 + 5 * F.depth)) =
        ⟨(5 * e.1 + 4) + 5, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfId]
    dsimp only [FOUniformSpec.rawFormula]
    simp only [hm, hd, ArithFormula.eval_and, eval_ltPowAdd2, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hv0 : v₀ < (F.circ n).width
    · have hv0' : v₀ < (n + 2) ^ F.deg := hw ▸ hv0
      by_cases hv1 : v₁ < (F.circ n).width
      · have hv1' : v₁ < (n + 2) ^ F.deg := hw ▸ hv1
        rw [hedge e n ⟨v₀, hv0⟩ ⟨v₁, hv1⟩]
        simp [hv0, hv0', hv1, hv1']
      · have hv1' : ¬(v₁ < (n + 2) ^ F.deg) := hw ▸ hv1
        simp [hv0, hv0', hv1, hv1']
    · have hv0' : ¬(v₀ < (n + 2) ^ F.deg) := hw ▸ hv0
      simp [hv0, hv0']

theorem dlogForm_eval_expFm {p depth deg : ℕ} (S : FOUniformSpec p depth deg)
    (fId : Fin (5 + 5 * depth)) (n v₀ v₁ : ℕ) :
    (S.dlogForm fId).eval S.expFm n ![v₀, v₁] =
      if S.isEdgeNeg fId then !((S.rawFormula fId).eval n ![v₀, v₁])
      else (S.rawFormula fId).eval n ![v₀, v₁] :=
  S.dlogForm_eval S.expFm S.compKDeg_mul_le_expFm fId n v₀ v₁

private theorem lt_two_add (q : ℕ) : q < 2 + q := by omega
private theorem succ_lt_two_add (q : ℕ) : q + 1 < 2 + q := by omega
private theorem add_two_lt_two_add_succ (q : ℕ) : q + 2 < 2 + (q + 1) := by omega

theorem evalLayer_stage0_flat {p depth deg : ℕ} (allowMaj : Bool)
    (S : FOUniformSpec p depth deg) (n : ℕ) (x : Fin (p * n) → Bool)
    (fId : Fin (5 + 5 * depth)) :
    ∀ (ℓ : ℕ) (_hℓ : ℓ ≤ S.maxFlatHeight)
      (q subId : ℕ) (φ : DlogQuantFormula (2 + q))
      (_hslice : SliceMatches (S.flatTable fId) q subId φ)
      (_hq : q + qDepth φ ≤ S.maxFlatHeight)
      (_hdep : qDepth φ ≤ ℓ)
      (env : Fin (2 + q) → ℕ)
      (_henv : ∀ i, env i < 2 ^ (S.expFm * (binLen n + 2))),
      let w := expWire S n 0 fId.1 subId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩)
        (xsOfEnv q env)
      ∀ (hw : w < ((S.foToDlogFam allowMaj).circ n).width),
        ((S.foToDlogFam allowMaj).circ n).evalLayer x ℓ ⟨w, hw⟩ =
          φ.eval S.expFm n env := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ q subId φ hslice hq hdep env henv w hw
    have hB_f : fId.1 < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    obtain ⟨hsub_lt, hnd_eq⟩ := sliceMatches_get0 hslice
    have hsub_len : subId < (S.flatTable fId).length := hsub_lt
    have hmax_nd := S.flatTable_length_le fId
    have hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    have hB_0 := henv ⟨q, by omega⟩
    have hB_1 := henv ⟨q + 1, by omega⟩
    have hB_xs := xsOfEnv_lt henv
    have hw_pow : w < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hst0 : binChunk w (S.expFm * (binLen n + 2)) S.slotStage = 0 :=
      binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hf0 : binChunk w (S.expFm * (binLen n + 2)) S.slotF = fId.1 :=
      binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hs0 : binChunk w (S.expFm * (binLen n + 2)) S.slotSub = subId :=
      binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hf_lt : binChunk w (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth := by
      rw [hf0]; exact fId.isLt
    have hfin_f : (⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩ :
        Fin (5 + 5 * depth)) = fId := Fin.ext hf0
    have hsub_lt' : binChunk w (S.expFm * (binLen n + 2)) S.slotSub <
        (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩).length := by
      rw [hs0, hfin_f]; exact hsub_len
    cases φ with
    | verum =>
      have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨0, .verum⟩ := by
        rw [hnd_eq, flattenAux_head]
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst0, hf_lt, ↓reduceDIte, hsub_lt']
      have hget : (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩)[
          binChunk w (S.expFm * (binLen n + 2)) S.slotSub]'hsub_lt' = ⟨0, .verum⟩ := by
        simp only [hs0, hfin_f]; exact htbl
      rw [hget]; rfl
    | falsum =>
      have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨0, .falsum⟩ := by
        rw [hnd_eq, flattenAux_head]
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst0, hf_lt, ↓reduceDIte, hsub_lt']
      have hget : (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩)[
          binChunk w (S.expFm * (binLen n + 2)) S.slotSub]'hsub_lt' = ⟨0, .falsum⟩ := by
        simp only [hs0, hfin_f]; exact htbl
      rw [hget]; rfl
    | leaf op =>
      have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨0, .leaf q (dlogSlotLoc q) op⟩ := by
        rw [hnd_eq, flattenAux_head]
      have hz : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) (2 + q) S.slotSub w = true :=
        zerosIco_expWire S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
          (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
          (fun j hj1 _ _ ↦ by
            dsimp [xsOfEnv]
            simp only [show ¬(j < q) by omega, ↓reduceDIte])
          (fun _ _ ↦ by omega)
          (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
      have hloc := expWire_slotLoc S n (by dsimp [qDepth] at hq; omega) env henv hB_f hB_s
      dsimp only [LayeredCircuit.evalLayer, FOUniformSpec.foToDlogFam, FOUniformSpec.expGate0]
      simp only [hw_pow, ↓reduceIte, hst0, hf_lt, ↓reduceDIte, hsub_lt']
      have hget : (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩)[
          binChunk w (S.expFm * (binLen n + 2)) S.slotSub]'hsub_lt' =
          ⟨0, .leaf q (dlogSlotLoc q) op⟩ := by
        simp only [hs0, hfin_f]; exact htbl
      rw [hget]
      dsimp only
      simp only [hz, ↓reduceIte, DlogQuantFormula.eval]
      congr 1; funext i; exact hloc i
    | and _ _ => simp [qDepth] at hdep
    | or _ _ => simp [qDepth] at hdep
    | ex _ => simp [qDepth] at hdep
    | all _ => simp [qDepth] at hdep
  | succ ℓ ih =>
    intro hℓ q subId φ hslice hq hdep env henv w hw
    have hB_f : fId.1 < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    obtain ⟨hsub_lt, hnd_eq⟩ := sliceMatches_get0 hslice
    have hmax_nd := S.flatTable_length_le fId
    have hB_s : subId < 2 ^ (S.expFm * (binLen n + 2)) :=
      S.const_lt_two_pow_chunkB n (by omega)
    have hB_0 := henv ⟨q, by omega⟩
    have hB_1 := henv ⟨q + 1, by omega⟩
    have hB_xs := xsOfEnv_lt henv
    have hw_pow : w < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
      expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hst0 : binChunk w (S.expFm * (binLen n + 2)) S.slotStage = 0 :=
      binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hf0 : binChunk w (S.expFm * (binLen n + 2)) S.slotF = fId.1 :=
      binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hs0 : binChunk w (S.expFm * (binLen n + 2)) S.slotSub = subId :=
      binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
    have hf_lt : binChunk w (S.expFm * (binLen n + 2)) S.slotF < 5 + 5 * depth := by
      rw [hf0]; exact fId.isLt
    have hfin_f : (⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩ :
        Fin (5 + 5 * depth)) = fId := Fin.ext hf0
    have hsub_lt' : binChunk w (S.expFm * (binLen n + 2)) S.slotSub <
        (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩).length := by
      rw [hs0, hfin_f]; exact hsub_lt
    have hℓ_H : ℓ < S.maxFlatHeight := by omega
    have hℓ_exp : ℓ < ((S.foToDlogFam allowMaj).circ n).depth := by
      dsimp [FOUniformSpec.foToDlogFam, FOUniformSpec.expDepth]; omega
    have hnd_h : ((flattenAux q subId φ)[0]'(flattenAux_nonempty q subId φ)).height =
        qDepth φ := by rw [flattenAux_head]; cases φ <;> rfl
    have htbl_h : ((S.flatTable fId)[subId]'hsub_lt).height = qDepth φ := by
      rw [hnd_eq, hnd_h]
    have hget_nd : (S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩)[
        binChunk w (S.expFm * (binLen n + 2)) S.slotSub]'hsub_lt' =
        (S.flatTable fId)[subId]'hsub_lt := by
      simp only [hs0, hfin_f]
    by_cases hlt_d : qDepth φ < ℓ + 1
    · have hdep' : qDepth φ ≤ ℓ := by omega
      have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩ ⟨w, hw⟩ = .or := by
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
        simp only [hw_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt']
        have hne : ((S.flatTable ⟨binChunk w (S.expFm * (binLen n + 2)) S.slotF, hf_lt⟩)[
            binChunk w (S.expFm * (binLen n + 2)) S.slotSub]'hsub_lt').height ≠ ℓ + 1 := by
          rw [hget_nd, htbl_h]; omega
        simp [hne]
      have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
          ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ_exp⟩ a ⟨w, hw⟩ = true ↔ a.1 = w := by
        intro a
        dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
        simp only [hw_pow, and_true]
        by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
        · simp only [ha_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd,
            htbl_h, hlt_d, Bool.and_eq_true, decide_eq_true_eq, FOUniformSpec.eqRange_iff]
          constructor
          · rintro ⟨⟨hstA, hfA, hsA⟩, heq⟩
            refine wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) (hsA.trans hs0)
              (heq 0 (by dsimp [FOUniformSpec.slotSub]; omega) |>.trans
                (binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
              (heq 1 (by dsimp [FOUniformSpec.slotSub]; omega) |>.trans
                (binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
              (fun j hj ↦ (heq (2 + j) (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj))
          · intro heqw; rw [heqw]
            exact ⟨⟨hst0, rfl, rfl⟩, fun _ _ ↦ rfl⟩
        · simp [ha_pow]; omega
      dsimp only [LayeredCircuit.evalLayer]
      simp only [hℓ_exp, ↓reduceDIte, hgate]
      have hih := ih (by omega) q subId φ hslice hq hdep' env henv hw
      rw [← hih]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨a, hae, hav⟩
        have haw : a = ⟨w, hw⟩ := Fin.ext ((hedge_iff a).mp hae)
        rwa [← haw]
      · intro hwv
        exact ⟨⟨w, hw⟩, (hedge_iff ⟨w, hw⟩).mpr rfl, hwv⟩
    · have hdep_eq : qDepth φ = ℓ + 1 := by omega
      cases φ with
      | verum => simp [qDepth] at hdep_eq
      | falsum => simp [qDepth] at hdep_eq
      | leaf _ => simp [qDepth] at hdep_eq
      | and φ₁ φ₂ =>
        set lId := subId + 1
        set rId := subId + 1 + (flattenAux q (subId + 1) φ₁).length
        have hsliceL := sliceMatches_and_left hslice
        have hsliceR := sliceMatches_and_right hslice
        obtain ⟨hl_lt, _⟩ := sliceMatches_get0 hsliceL
        obtain ⟨hr_lt, _⟩ := sliceMatches_get0 hsliceR
        have hB_l : lId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        have hB_r : rId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        let wL := expWire S n 0 fId.1 lId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩)
          (xsOfEnv q env)
        let wR := expWire S n 0 fId.1 rId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩)
          (xsOfEnv q env)
        have hwL_pow : wL < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
          expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs
        have hwR_pow : wR < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
          expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs
        have hwL_w : wL < ((S.foToDlogFam allowMaj).circ n).width :=
          lt_of_lt_of_le hwL_pow (two_pow_slotCount_le_width S n)
        have hwR_w : wR < ((S.foToDlogFam allowMaj).circ n).width :=
          lt_of_lt_of_le hwR_pow (two_pow_slotCount_le_width S n)
        have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨ℓ + 1, .bin true lId rId⟩ := by
          rw [hnd_eq, flattenAux_head, ← hdep_eq]
        have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩ ⟨w, hw⟩ = .and := by
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
          simp only [hw_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd, htbl]
        have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
            ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ_exp⟩ a ⟨w, hw⟩ = true ↔
              (a.1 = wL ∨ a.1 = wR) := by
          intro a
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          simp only [hw_pow, and_true]
          by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
          · simp only [ha_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd,
              htbl, show ¬(ℓ + 1 < ℓ + 1) by omega, Bool.and_eq_true, decide_eq_true_eq,
              FOUniformSpec.eqRange_iff]
            constructor
            · rintro ⟨⟨hstA, hfA, hsA⟩, heq⟩
              rcases hsA with hl | hr
              · left
                exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hl
                  ((heq 0 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  ((heq 1 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  (fun j hj ↦ (heq (2 + j) (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj))
              · right
                exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hr
                  ((heq 0 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  ((heq 1 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  (fun j hj ↦ (heq (2 + j) (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj))
            · rintro (heqL | heqR)
              · rw [heqL]
                exact ⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                  (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs).trans
                    hf0.symm,
                  Or.inl (binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs)⟩,
                  fun s hs ↦ by
                    have hsub_s : s < S.maxFlatHeight + 2 := by
                      dsimp [FOUniformSpec.slotSub] at hs; omega
                    rcases eq_or_ne s 0 with rfl | hs0'
                    · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                        binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                    · rcases eq_or_ne s 1 with rfl | hs1'
                      · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                          binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                      · have hj : s - 2 < S.maxFlatHeight := by omega
                        rw [show s = 2 + (s - 2) by omega,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs hj,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj]⟩
              · rw [heqR]
                exact ⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                  (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs).trans
                    hf0.symm,
                  Or.inr (binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs)⟩,
                  fun s hs ↦ by
                    have hsub_s : s < S.maxFlatHeight + 2 := by
                      dsimp [FOUniformSpec.slotSub] at hs; omega
                    rcases eq_or_ne s 0 with rfl | hs0'
                    · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                        binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                    · rcases eq_or_ne s 1 with rfl | hs1'
                      · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                          binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                      · have hj : s - 2 < S.maxFlatHeight := by omega
                        rw [show s = 2 + (s - 2) by omega,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs hj,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj]⟩
          · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff, not_or]
            exact ⟨by omega, by omega⟩
        have hq1 : qDepth φ₁ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        have hq2 : qDepth φ₂ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        have ihL := ih (by omega) q lId φ₁ hsliceL (by omega) hq1 env henv hwL_w
        have ihR := ih (by omega) q rId φ₂ hsliceR (by omega) hq2 env henv hwR_w
        dsimp only [LayeredCircuit.evalLayer, DlogQuantFormula.eval]
        simp only [hℓ_exp, ↓reduceDIte, hgate]
        rw [← ihL, ← ihR]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        constructor
        · intro hall
          exact ⟨hall ⟨wL, hwL_w⟩ ((hedge_iff ⟨wL, hwL_w⟩).mpr (Or.inl rfl)),
            hall ⟨wR, hwR_w⟩ ((hedge_iff ⟨wR, hwR_w⟩).mpr (Or.inr rfl))⟩
        · rintro ⟨hL, hR⟩ a ha
          rcases (hedge_iff a).mp ha with haL | haR
          · have : a = ⟨wL, hwL_w⟩ := Fin.ext haL; rwa [this]
          · have : a = ⟨wR, hwR_w⟩ := Fin.ext haR; rwa [this]
      | or φ₁ φ₂ =>
        set lId := subId + 1
        set rId := subId + 1 + (flattenAux q (subId + 1) φ₁).length
        have hsliceL := sliceMatches_or_left hslice
        have hsliceR := sliceMatches_or_right hslice
        obtain ⟨hl_lt, _⟩ := sliceMatches_get0 hsliceL
        obtain ⟨hr_lt, _⟩ := sliceMatches_get0 hsliceR
        have hB_l : lId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        have hB_r : rId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        let wL := expWire S n 0 fId.1 lId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩)
          (xsOfEnv q env)
        let wR := expWire S n 0 fId.1 rId (env ⟨q, by omega⟩) (env ⟨q + 1, by omega⟩)
          (xsOfEnv q env)
        have hwL_pow : wL < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
          expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs
        have hwR_pow : wR < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) :=
          expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs
        have hwL_w : wL < ((S.foToDlogFam allowMaj).circ n).width :=
          lt_of_lt_of_le hwL_pow (two_pow_slotCount_le_width S n)
        have hwR_w : wR < ((S.foToDlogFam allowMaj).circ n).width :=
          lt_of_lt_of_le hwR_pow (two_pow_slotCount_le_width S n)
        have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨ℓ + 1, .bin false lId rId⟩ := by
          rw [hnd_eq, flattenAux_head, ← hdep_eq]
        have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩ ⟨w, hw⟩ = .or := by
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
          simp only [hw_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd, htbl]
        have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
            ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ_exp⟩ a ⟨w, hw⟩ = true ↔
              (a.1 = wL ∨ a.1 = wR) := by
          intro a
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          simp only [hw_pow, and_true]
          by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
          · simp only [ha_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd,
              htbl, show ¬(ℓ + 1 < ℓ + 1) by omega, Bool.and_eq_true, decide_eq_true_eq,
              FOUniformSpec.eqRange_iff]
            constructor
            · rintro ⟨⟨hstA, hfA, hsA⟩, heq⟩
              rcases hsA with hl | hr
              · left
                exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hl
                  ((heq 0 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  ((heq 1 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  (fun j hj ↦ (heq (2 + j) (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj))
              · right
                exact wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hr
                  ((heq 0 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  ((heq 1 (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                  (fun j hj ↦ (heq (2 + j) (by dsimp [FOUniformSpec.slotSub]; omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj))
            · rintro (heqL | heqR)
              · rw [heqL]
                exact ⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                  (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs).trans
                    hf0.symm,
                  Or.inl (binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs)⟩,
                  fun s hs ↦ by
                    have hsub_s : s < S.maxFlatHeight + 2 := by
                      dsimp [FOUniformSpec.slotSub] at hs; omega
                    rcases eq_or_ne s 0 with rfl | hs0'
                    · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                        binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                    · rcases eq_or_ne s 1 with rfl | hs1'
                      · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs,
                          binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                      · have hj : s - 2 < S.maxFlatHeight := by omega
                        rw [show s = 2 + (s - 2) by omega,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_l hB_0 hB_1 hB_xs hj,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj]⟩
              · rw [heqR]
                exact ⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                  (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs).trans
                    hf0.symm,
                  Or.inr (binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs)⟩,
                  fun s hs ↦ by
                    have hsub_s : s < S.maxFlatHeight + 2 := by
                      dsimp [FOUniformSpec.slotSub] at hs; omega
                    rcases eq_or_ne s 0 with rfl | hs0'
                    · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                        binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                    · rcases eq_or_ne s 1 with rfl | hs1'
                      · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs,
                          binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                      · have hj : s - 2 < S.maxFlatHeight := by omega
                        rw [show s = 2 + (s - 2) by omega,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_r hB_0 hB_1 hB_xs hj,
                          binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj]⟩
          · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff, not_or]
            exact ⟨by omega, by omega⟩
        have hq1 : qDepth φ₁ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        have hq2 : qDepth φ₂ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        have ihL := ih (by omega) q lId φ₁ hsliceL (by omega) hq1 env henv hwL_w
        have ihR := ih (by omega) q rId φ₂ hsliceR (by omega) hq2 env henv hwR_w
        dsimp only [LayeredCircuit.evalLayer, DlogQuantFormula.eval]
        simp only [hℓ_exp, ↓reduceDIte, hgate]
        rw [← ihL, ← ihR]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.or_eq_true]
        constructor
        · rintro ⟨a, ha, hav⟩
          rcases (hedge_iff a).mp ha with haL | haR
          · left; have : a = ⟨wL, hwL_w⟩ := Fin.ext haL; rwa [← this]
          · right; have : a = ⟨wR, hwR_w⟩ := Fin.ext haR; rwa [← this]
        · rintro (hL | hR)
          · exact ⟨⟨wL, hwL_w⟩, (hedge_iff ⟨wL, hwL_w⟩).mpr (Or.inl rfl), hL⟩
          · exact ⟨⟨wR, hwR_w⟩, (hedge_iff ⟨wR, hwR_w⟩).mpr (Or.inr rfl), hR⟩
      | ex φ₁ =>
        set bId := subId + 1
        have hsliceB := sliceMatches_ex hslice
        obtain ⟨hb_lt, _⟩ := sliceMatches_get0 hsliceB
        have hB_b : bId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨ℓ + 1, .quant q false bId⟩ := by
          rw [hnd_eq, flattenAux_head, ← hdep_eq]
        have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩ ⟨w, hw⟩ = .or := by
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
          simp only [hw_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd, htbl]
        let wOf : ℕ → ℕ := fun y ↦
          expWire S n 0 fId.1 bId
            ((Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩)
            ((Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩)
            (xsOfEnv (q + 1) (Fin.cons y env : Fin (2 + (q + 1)) → ℕ))
        have hwOf_lt : ∀ y < 2 ^ (S.expFm * (binLen n + 2)),
            wOf y < ((S.foToDlogFam allowMaj).circ n).width := fun y hy ↦ by
          have henv' : ∀ i : Fin (2 + (q + 1)),
              (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          exact expWire_lt_width S n (Nat.two_pow_pos _) hB_f hB_b (henv' _) (henv' _)
            (xsOfEnv_lt henv')
        have hq_le_H : q < S.maxFlatHeight := by dsimp [qDepth] at hq; omega
        have hw_q0 : binChunk w (S.expFm * (binLen n + 2)) (2 + q) = 0 := by
          rw [binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hq_le_H]
          dsimp [xsOfEnv]
          simp only [lt_irrefl, ↓reduceDIte]
        have hw_zs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) (2 + q + 1) S.slotSub w =
            true :=
          zerosIco_expWire S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
            (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
            (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
            (fun j hj1 _ _ ↦ by
              dsimp [xsOfEnv]
              simp only [show ¬(j < q) by omega, ↓reduceDIte])
            (fun _ _ ↦ by omega)
            (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
        have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
            ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ_exp⟩ a ⟨w, hw⟩ = true ↔
              ∃ y < 2 ^ (S.expFm * (binLen n + 2)), a.1 = wOf y := by
          intro a
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          simp only [hw_pow, and_true]
          by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
          · simp only [ha_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd,
              htbl, show ¬(ℓ + 1 < ℓ + 1) by omega, hw_q0, hw_zs, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, FOUniformSpec.eqRange_iff]
            constructor
            · rintro ⟨⟨⟨hstA, hfA, hsA, _⟩, heq⟩, hza⟩
              refine ⟨binChunk a.1 (S.expFm * (binLen n + 2)) (2 + q),
                binChunk_lt_two_pow _ _ _, ?_⟩
              set y := binChunk a.1 (S.expFm * (binLen n + 2)) (2 + q)
              have hix0 : (⟨q + 1, lt_two_add (q + 1)⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q, lt_two_add q⟩ := Fin.ext rfl
              have hc0 : (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩ =
                  env ⟨q, lt_two_add q⟩ := by rw [hix0]; rfl
              have hix1 : (⟨q + 2, add_two_lt_two_add_succ q⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q + 1, succ_lt_two_add q⟩ := Fin.ext rfl
              have hc1 :
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩ =
                  env ⟨q + 1, succ_lt_two_add q⟩ := by rw [hix1]; rfl
              refine wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hsA
                ((heq 0 (by omega)).trans (by
                  rw [hc0]
                  exact binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                ((heq 1 (by omega)).trans (by
                  rw [hc1]
                  exact binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                (fun j hj ↦ ?_)
              rw [xsOfEnv_cons]
              by_cases hjq : j = q
              · subst hjq; simp [y]
              · simp only [hjq, ↓reduceIte]
                by_cases hjlt : j < q
                · exact (heq (2 + j) (by omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj)
                · have hx0 : xsOfEnv q env j = 0 := by
                    dsimp [xsOfEnv]
                    simp only [hjlt, ↓reduceDIte]
                  rw [hx0]
                  exact zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega)
            · rintro ⟨y, hy, heqa⟩
              rw [heqa]
              have henv' : ∀ i : Fin (2 + (q + 1)),
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
                fun i ↦ by
                  induction i using Fin.cases with
                  | zero => exact hy
                  | succ j => exact henv j
              have h0' := henv' ⟨q + 1, lt_two_add (q + 1)⟩
              have h1' := henv' ⟨q + 2, add_two_lt_two_add_succ q⟩
              have hxs' := xsOfEnv_lt henv'
              have hix0 : (⟨q + 1, lt_two_add (q + 1)⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q, lt_two_add q⟩ := Fin.ext rfl
              have hc0 : (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩ =
                  env ⟨q, lt_two_add q⟩ := by rw [hix0]; rfl
              have hix1 : (⟨q + 2, add_two_lt_two_add_succ q⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q + 1, succ_lt_two_add q⟩ := Fin.ext rfl
              have hc1 :
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩ =
                  env ⟨q + 1, succ_lt_two_add q⟩ := by rw [hix1]; rfl
              refine ⟨⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs',
                (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs').trans hf0.symm,
                binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', trivial⟩,
                fun s hs ↦ ?_⟩, ?_⟩
              · rcases eq_or_ne s 0 with rfl | hs0'
                · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', hc0,
                    binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                · rcases eq_or_ne s 1 with rfl | hs1'
                  · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', hc1,
                      binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                  · have hj : s - 2 < S.maxFlatHeight := by omega
                    rw [show s = 2 + (s - 2) by omega,
                      binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs' hj,
                      binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj,
                      xsOfEnv_cons]
                    simp only [show s - 2 ≠ q by omega, ↓reduceIte]
              · exact zerosIco_expWire S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs'
                  (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                  (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
                  (fun j hj1 _ _ ↦ by
                    dsimp [xsOfEnv]
                    simp only [show ¬(j < q + 1) by omega, ↓reduceDIte])
                  (fun _ _ ↦ by omega)
                  (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
          · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
            intro y hy heq
            have : wOf y < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) := by
              have henv' : ∀ i : Fin (2 + (q + 1)),
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
                fun i ↦ by
                  induction i using Fin.cases with
                  | zero => exact hy
                  | succ j => exact henv j
              exact expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_b (henv' _) (henv' _)
                (xsOfEnv_lt henv')
            omega
        have hq1 : qDepth φ₁ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        dsimp only [LayeredCircuit.evalLayer, DlogQuantFormula.eval]
        simp only [hℓ_exp, ↓reduceDIte, hgate]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨a, ha, hav⟩
          obtain ⟨y, hy, ha_eq⟩ := (hedge_iff a).mp ha
          let env' : Fin (2 + (q + 1)) → ℕ := Fin.cons y env
          have henv' : ∀ i : Fin (2 + (q + 1)), env' i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          have ihB := ih (by omega) (q + 1) bId φ₁ hsliceB (by dsimp [qDepth] at hq; omega) hq1
            env' henv' (hwOf_lt y hy)
          have ha_fin : a = ⟨wOf y, hwOf_lt y hy⟩ := Fin.ext ha_eq
          rw [ha_fin, ihB] at hav
          exact ⟨y, hy, hav⟩
        · rintro ⟨y, hy, hy_eval⟩
          let env' : Fin (2 + (q + 1)) → ℕ := Fin.cons y env
          have henv' : ∀ i : Fin (2 + (q + 1)), env' i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          have ihB := ih (by omega) (q + 1) bId φ₁ hsliceB (by dsimp [qDepth] at hq; omega) hq1
            env' henv' (hwOf_lt y hy)
          refine ⟨⟨wOf y, hwOf_lt y hy⟩, (hedge_iff _).mpr ⟨y, hy, rfl⟩, ?_⟩
          rwa [ihB]
      | all φ₁ =>
        set bId := subId + 1
        have hsliceB := sliceMatches_all hslice
        obtain ⟨hb_lt, _⟩ := sliceMatches_get0 hsliceB
        have hB_b : bId < 2 ^ (S.expFm * (binLen n + 2)) :=
          S.const_lt_two_pow_chunkB n (by omega)
        have htbl : (S.flatTable fId)[subId]'hsub_lt = ⟨ℓ + 1, .quant q true bId⟩ := by
          rw [hnd_eq, flattenAux_head, ← hdep_eq]
        have hgate : ((S.foToDlogFam allowMaj).circ n).gateLayer ⟨ℓ, hℓ_exp⟩ ⟨w, hw⟩ = .and := by
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expGateLayer]
          simp only [hw_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd, htbl]
        let wOf : ℕ → ℕ := fun y ↦
          expWire S n 0 fId.1 bId
            ((Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩)
            ((Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩)
            (xsOfEnv (q + 1) (Fin.cons y env : Fin (2 + (q + 1)) → ℕ))
        have hwOf_lt : ∀ y < 2 ^ (S.expFm * (binLen n + 2)),
            wOf y < ((S.foToDlogFam allowMaj).circ n).width := fun y hy ↦ by
          have henv' : ∀ i : Fin (2 + (q + 1)),
              (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          exact expWire_lt_width S n (Nat.two_pow_pos _) hB_f hB_b (henv' _) (henv' _)
            (xsOfEnv_lt henv')
        have hq_le_H : q < S.maxFlatHeight := by dsimp [qDepth] at hq; omega
        have hw_q0 : binChunk w (S.expFm * (binLen n + 2)) (2 + q) = 0 := by
          rw [binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hq_le_H]
          dsimp [xsOfEnv]
          simp only [lt_irrefl, ↓reduceDIte]
        have hw_zs : FOUniformSpec.zerosIco (S.expFm * (binLen n + 2)) (2 + q + 1) S.slotSub w =
            true :=
          zerosIco_expWire S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs
            (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
            (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
            (fun j hj1 _ _ ↦ by
              dsimp [xsOfEnv]
              simp only [show ¬(j < q) by omega, ↓reduceDIte])
            (fun _ _ ↦ by omega)
            (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
        have hedge_iff : ∀ a : Fin ((S.foToDlogFam allowMaj).circ n).width,
            ((S.foToDlogFam allowMaj).circ n).edge ⟨ℓ, hℓ_exp⟩ a ⟨w, hw⟩ = true ↔
              ∃ y < 2 ^ (S.expFm * (binLen n + 2)), a.1 = wOf y := by
          intro a
          dsimp only [FOUniformSpec.foToDlogFam, FOUniformSpec.expEdge]
          simp only [hw_pow, and_true]
          by_cases ha_pow : a.1 < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2)))
          · simp only [ha_pow, ↓reduceIte, hℓ_H, hst0, hf_lt, ↓reduceDIte, hsub_lt', hget_nd,
              htbl, show ¬(ℓ + 1 < ℓ + 1) by omega, hw_q0, hw_zs, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, FOUniformSpec.eqRange_iff]
            constructor
            · rintro ⟨⟨⟨hstA, hfA, hsA, _⟩, heq⟩, hza⟩
              refine ⟨binChunk a.1 (S.expFm * (binLen n + 2)) (2 + q),
                binChunk_lt_two_pow _ _ _, ?_⟩
              set y := binChunk a.1 (S.expFm * (binLen n + 2)) (2 + q)
              have hix0 : (⟨q + 1, lt_two_add (q + 1)⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q, lt_two_add q⟩ := Fin.ext rfl
              have hc0 : (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩ =
                  env ⟨q, lt_two_add q⟩ := by rw [hix0]; rfl
              have hix1 : (⟨q + 2, add_two_lt_two_add_succ q⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q + 1, succ_lt_two_add q⟩ := Fin.ext rfl
              have hc1 :
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩ =
                  env ⟨q + 1, succ_lt_two_add q⟩ := by rw [hix1]; rfl
              refine wire_eq_expWire_of_chunks S n a.1 ha_pow hstA (hfA.trans hf0) hsA
                ((heq 0 (by omega)).trans (by
                  rw [hc0]
                  exact binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                ((heq 1 (by omega)).trans (by
                  rw [hc1]
                  exact binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs))
                (fun j hj ↦ ?_)
              rw [xsOfEnv_cons]
              by_cases hjq : j = q
              · subst hjq; simp [y]
              · simp only [hjq, ↓reduceIte]
                by_cases hjlt : j < q
                · exact (heq (2 + j) (by omega)).trans
                    (binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj)
                · have hx0 : xsOfEnv q env j = 0 := by
                    dsimp [xsOfEnv]
                    simp only [hjlt, ↓reduceDIte]
                  rw [hx0]
                  exact zerosIco_elim hza (by omega) (by dsimp [FOUniformSpec.slotSub]; omega)
            · rintro ⟨y, hy, heqa⟩
              rw [heqa]
              have henv' : ∀ i : Fin (2 + (q + 1)),
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
                fun i ↦ by
                  induction i using Fin.cases with
                  | zero => exact hy
                  | succ j => exact henv j
              have h0' := henv' ⟨q + 1, lt_two_add (q + 1)⟩
              have h1' := henv' ⟨q + 2, add_two_lt_two_add_succ q⟩
              have hxs' := xsOfEnv_lt henv'
              have hix0 : (⟨q + 1, lt_two_add (q + 1)⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q, lt_two_add q⟩ := Fin.ext rfl
              have hc0 : (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 1, lt_two_add (q + 1)⟩ =
                  env ⟨q, lt_two_add q⟩ := by rw [hix0]; rfl
              have hix1 : (⟨q + 2, add_two_lt_two_add_succ q⟩ : Fin (2 + (q + 1))) =
                  Fin.succ ⟨q + 1, succ_lt_two_add q⟩ := Fin.ext rfl
              have hc1 :
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) ⟨q + 2, add_two_lt_two_add_succ q⟩ =
                  env ⟨q + 1, succ_lt_two_add q⟩ := by rw [hix1]; rfl
              refine ⟨⟨⟨binChunk_expWire_stage S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs',
                (binChunk_expWire_f S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs').trans hf0.symm,
                binChunk_expWire_sub S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', trivial⟩,
                fun s hs ↦ ?_⟩, ?_⟩
              · rcases eq_or_ne s 0 with rfl | hs0'
                · rw [binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', hc0,
                    binChunk_expWire_0 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                · rcases eq_or_ne s 1 with rfl | hs1'
                  · rw [binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs', hc1,
                      binChunk_expWire_1 S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs]
                  · have hj : s - 2 < S.maxFlatHeight := by omega
                    rw [show s = 2 + (s - 2) by omega,
                      binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs' hj,
                      binChunk_expWire_x S n (Nat.two_pow_pos _) hB_f hB_s hB_0 hB_1 hB_xs hj,
                      xsOfEnv_cons]
                    simp only [show s - 2 ≠ q by omega, ↓reduceIte]
              · exact zerosIco_expWire S n (Nat.two_pow_pos _) hB_f hB_b h0' h1' hxs'
                  (by dsimp [FOUniformSpec.slotStage, FOUniformSpec.slotSub]; omega)
                  (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
                  (fun j hj1 _ _ ↦ by
                    dsimp [xsOfEnv]
                    simp only [show ¬(j < q + 1) by omega, ↓reduceDIte])
                  (fun _ _ ↦ by omega)
                  (fun _ _ ↦ by dsimp [FOUniformSpec.slotF, FOUniformSpec.slotSub] at *; omega)
          · simp only [ha_pow, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
            intro y hy heq
            have : wOf y < 2 ^ (S.slotCount * (S.expFm * (binLen n + 2))) := by
              have henv' : ∀ i : Fin (2 + (q + 1)),
                  (Fin.cons y env : Fin (2 + (q + 1)) → ℕ) i < 2 ^ (S.expFm * (binLen n + 2)) :=
                fun i ↦ by
                  induction i using Fin.cases with
                  | zero => exact hy
                  | succ j => exact henv j
              exact expWire_lt_pow S n (Nat.two_pow_pos _) hB_f hB_b (henv' _) (henv' _)
                (xsOfEnv_lt henv')
            omega
        have hq1 : qDepth φ₁ ≤ ℓ := by dsimp [qDepth] at hdep_eq; omega
        dsimp only [LayeredCircuit.evalLayer, DlogQuantFormula.eval]
        simp only [hℓ_exp, ↓reduceDIte, hgate]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro hall y hy
          let env' : Fin (2 + (q + 1)) → ℕ := Fin.cons y env
          have henv' : ∀ i : Fin (2 + (q + 1)), env' i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          have ihB := ih (by omega) (q + 1) bId φ₁ hsliceB (by dsimp [qDepth] at hq; omega) hq1
            env' henv' (hwOf_lt y hy)
          rw [← ihB]
          exact hall ⟨wOf y, hwOf_lt y hy⟩ ((hedge_iff _).mpr ⟨y, hy, rfl⟩)
        · intro hall a ha
          obtain ⟨y, hy, ha_eq⟩ := (hedge_iff a).mp ha
          let env' : Fin (2 + (q + 1)) → ℕ := Fin.cons y env
          have henv' : ∀ i : Fin (2 + (q + 1)), env' i < 2 ^ (S.expFm * (binLen n + 2)) :=
            fun i ↦ by
              induction i using Fin.cases with
              | zero => exact hy
              | succ j => exact henv j
          have ihB := ih (by omega) (q + 1) bId φ₁ hsliceB (by dsimp [qDepth] at hq; omega) hq1
            env' henv' (hwOf_lt y hy)
          have ha_fin : a = ⟨wOf y, hwOf_lt y hy⟩ := Fin.ext ha_eq
          rw [ha_fin, ihB]
          exact hall y hy

end Papers.lipics_mfcs_2024_10
