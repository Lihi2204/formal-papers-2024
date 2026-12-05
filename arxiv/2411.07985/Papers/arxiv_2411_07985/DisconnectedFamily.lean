module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import Papers.arxiv_2411_07985.Defs

/-!
# Largest Disconnected Subfamilies of the Boolean Lattice

Iterated Kruskal--Katona shadow theorem (`thm:KrKa`) and sharp upper bound on the cardinality of a
disconnected subfamily $\mathcal{F} \subseteq 2^{[n]}$ (`Theorem \ref{disconnected}`), matching
Sections 1 and 4 of Galliano and Kang, *Largest component in Boolean sublattices*
(`arXiv:2411.07985`).

## Main declarations

- Iterated Kruskal--Katona (`thm:KrKa`): `macaulayIterShadow`, `macaulayCascadeShadowSum`,
  `kruskalKatona_iterated`, `card_filter_subset_ge_macaulayCascade`.
- Optimal disconnected splits & Section 4 closures: `IsOptimalDisconnected`, `IsSplit`,
  `exists_optimalDisconnected_superset`, `exists_isSplit_of_isDisconnected`,
  `upClosure_inter_downClosure_eq`, `disjoint_upClosure_downClosure`,
  `disjoint_upClosure_fPlus_downClosure_fMinus`, `fPlus_nonempty_and_fMinus_nonempty`.
- Key, technical, and main bounds: `downLayer_inter_sdiff_nonempty_of_mem_fPlus`,
  `card_sub_one_le_card_fMinus_filter_of_mem_fPlus`,
  `sub_card_sub_one_le_card_fPlus_filter_of_mem_fMinus`,
  `two_pow_succ_sub_one_le_card_downClosure`, `two_pow_sub_succ_sub_one_le_card_upClosure`,
  `card_upClosure_fPlus_add_card_downClosure_fMinus_ge`,
  `card_le_of_isDisconnected`, `exists_isDisconnected_card_eq`.

## Source correspondence

`condsperner.tex` (`arXiv:2411.07985`, 17 March 2025): `thm:KrKa` (`215-224`),
`Theorem \ref{disconnected}` (`177-188`, `1120-1130`), and Section 4 (`885-1130`).
-/

public section

namespace Papers.arxiv_2411_07985

open Finset
open scoped FinsetFamily

/-! ### 1. Iterated Kruskal--Katona Theorem -/

section IteratedKruskalKatona

/-- The `r`-times iterated Kruskal--Katona numerical lower shadow of `c` starting at `k`. -/
def macaulayIterShadow (k : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | r + 1, c => Nat.macaulayShadow (k - r) (macaulayIterShadow k r c)

/-- Definitional expansion of `macaulayIterShadow`. -/
theorem macaulayIterShadow_def (k r c : ℕ) : macaulayIterShadow k r c = match r with
    | 0 => c | r' + 1 => Nat.macaulayShadow (k - r') (macaulayIterShadow k r' c) := by
  cases r <;> rw [macaulayIterShadow]

@[simp, grind =]
theorem macaulayIterShadow_zero (k c : ℕ) : macaulayIterShadow k 0 c = c := by
  rw [macaulayIterShadow]

@[simp, grind =]
theorem macaulayIterShadow_succ (k r c : ℕ) :
    macaulayIterShadow k (r + 1) c = Nat.macaulayShadow (k - r) (macaulayIterShadow k r c) := by
  rw [macaulayIterShadow]

/-- The `r`-step Kruskal--Katona binomial cascade sum
$\sum_{i=0}^{k-1} \binom{a_i}{i + 1 - r}$ over active terms $r \le i + 1 \le a_i$. -/
def macaulayCascadeShadowSum {k : ℕ} (a : Fin k → ℕ) (r : ℕ) : ℕ :=
  ∑ i : Fin k, if r ≤ i.val + 1 ∧ i.val + 1 ≤ a i then (a i).choose (i.val + 1 - r) else 0

/-- Definitional expansion of `macaulayCascadeShadowSum`. -/
theorem macaulayCascadeShadowSum_def {k : ℕ} (a : Fin k → ℕ) (r : ℕ) :
    macaulayCascadeShadowSum a r = ∑ i : Fin k,
      if r ≤ i.val + 1 ∧ i.val + 1 ≤ a i then (a i).choose (i.val + 1 - r) else 0 := by
  rw [macaulayCascadeShadowSum]

private lemma hockey_stick_add_one (m q : ℕ) :
    1 + ∑ j ∈ range (q + 1), (m + j).choose (j + 1) = (m + q + 1).choose (q + 1) := by
  induction q with
  | zero => simp [Nat.choose_one_right, add_comm]
  | succ q ih => rw [sum_range_succ, ← add_assoc, ih, add_assoc m q 1, ← Nat.choose_succ_succ]

private lemma strictMono_le_add_sub {d : ℕ} {a : Fin d → ℕ} (ha : StrictMono a)
    {i j : Fin d} (hij : i ≤ j) : a i + (j.val - i.val) ≤ a j := by
  suffices h : ∀ k (hk : i.val + k < d), a i + k ≤ a ⟨i.val + k, hk⟩ by
    simpa [Nat.add_sub_cancel' hij] using h (j.val - i.val) (by omega)
  intro k; induction k with
  | zero => exact fun _ ↦ by simp
  | succ k ih =>
    exact fun hk ↦ by
      have := ih (by omega); have := ha (show (⟨i.val + k, by omega⟩ : Fin d) <
        ⟨i.val + (k + 1), hk⟩ from Nat.lt_succ_self _); omega

private lemma sum_fin_split_at {k r : ℕ} (hr : r ≤ k) (f : Fin k → ℕ) :
    ∑ i : Fin k, f i =
      ∑ i ∈ Finset.univ with i.val < r, f i + ∑ j : Fin (k - r), f ⟨j.val + r, by omega⟩ := by
  rw [← sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i.val < r) f]; congr 1
  exact (sum_bij (fun (j : Fin (k - r)) _ ↦ (⟨j.val + r, by omega⟩ : Fin k))
    (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, by simp⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi ↦ ⟨⟨i.val - r, by have := (mem_filter.mp hi).2; simp at this; omega⟩,
      mem_univ _, Fin.ext (by have := (mem_filter.mp hi).2; simp at this; dsimp; omega)⟩)
    (fun _ _ ↦ rfl)).symm

private lemma macaulayShadow_macaulayBinomVal_add_one :
    ∀ (d : ℕ) (hd : 1 ≤ d) (b : Fin d → ℕ), StrictMono b → 2 ≤ b ⟨0, hd⟩ →
      Nat.macaulayShadow d (Nat.macaulayBinomVal d b + 1) =
        Nat.macaulayShadow d (Nat.macaulayBinomVal d b)
  | 0, hd, _, _, _ => by omega
  | 1, _, b, _, hb0 => by
    have h1 : 1 ≤ Nat.macaulayBinomVal 1 b := by
      simpa [Nat.macaulayBinomVal_def] using le_trans (by omega) hb0
    rw [Nat.macaulayShadow_one (by omega), Nat.macaulayShadow_one h1]
  | e + 2, _, b, hb, hb0 => by
    let b₀ : Fin (e + 1) → ℕ := fun i ↦ b i.castSucc
    let m := b (Fin.last (e + 1)); let s := Nat.macaulayBinomVal (e + 1) b₀
    have hm_ge : e + 3 ≤ m := by
      have h := strictMono_le_add_sub hb (Fin.zero_le (Fin.last (e + 1)))
      change b ⟨0, by omega⟩ + ((Fin.last (e + 1)).val - 0) ≤ m at h
      simp only [Fin.val_last] at h; omega
    have hb₀_mono : StrictMono b₀ := fun _ _ hij ↦ hb (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hs_lt : s < m.choose (e + 1) := by
      have hle : s ≤ ∑ i : Fin (e + 1), (m - (e + 1) + i.val).choose (i.val + 1) :=
        sum_le_sum fun i _ ↦ Nat.choose_le_choose _ (by
          have := strictMono_le_add_sub hb (Fin.le_last i.castSucc); dsimp [b₀, m] at this ⊢; omega)
      have hhs := hockey_stick_add_one (m - (e + 1)) e
      rw [show m - (e + 1) + e + 1 = m by omega, ← Fin.sum_univ_eq_sum_range] at hhs; omega
    have hval : Nat.macaulayBinomVal (e + 2) b = m.choose (e + 2) + s := by
      rw [Nat.macaulayBinomVal_def, Fin.sum_univ_castSucc, add_comm]; rfl
    by_cases hlt : s + 1 < m.choose (e + 1)
    · rw [hval, add_assoc, Nat.macaulayShadow_choose_add (by omega) (by omega) hlt,
        Nat.macaulayShadow_choose_add (by omega) (by omega) hs_lt,
        macaulayShadow_macaulayBinomVal_add_one (e + 1) (by omega) b₀ hb₀_mono hb0]
    · have heq : s + 1 = m.choose (e + 1) := by omega
      rw [hval, show m.choose (e + 2) + s + 1 = (m + 1).choose (e + 2) by
          rw [add_assoc, heq, add_comm, ← Nat.choose_succ_succ],
        Nat.macaulayShadow_choose (by omega) (by omega),
        Nat.macaulayShadow_choose_add (by omega) (by omega) hs_lt,
        ← macaulayShadow_macaulayBinomVal_add_one (e + 1) (by omega) b₀ hb₀_mono hb0,
        heq, Nat.macaulayShadow_choose (by omega) (by omega),
        show e + 2 - 1 = e + 1 by omega, show e + 1 - 1 = e by omega,
        Nat.choose_succ_succ, add_comm]

private def shiftedCascade {k : ℕ} (a : Fin k → ℕ) (r : ℕ) (j : Fin (k - r)) : ℕ :=
  let idx : Fin k := ⟨j.val + r, by omega⟩; if idx.val + 1 ≤ a idx then a idx else j.val

private lemma shiftedCascade_strictMono {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) (r : ℕ) :
    StrictMono (shiftedCascade a r) := fun j₁ j₂ hj ↦ by
  have hjv : j₁.val < j₂.val := hj; dsimp only [shiftedCascade]; split_ifs
  · exact ha (show j₁.val + r < j₂.val + r by omega)
  · have := strictMono_le_add_sub ha (Fin.le_def.mpr (by dsimp; omega) :
      (⟨j₁.val + r, by omega⟩ : Fin k) ≤ ⟨j₂.val + r, by omega⟩); dsimp at this; omega
  · omega
  · exact hjv

private lemma macaulayCascadeShadowSum_shift {k : ℕ} (a : Fin k → ℕ) {r : ℕ} (hr : 1 ≤ r)
    (hrk : r < k) : macaulayCascadeShadowSum a r =
      (if r ≤ a ⟨r - 1, by omega⟩ then 1 else 0) +
        Nat.macaulayBinomVal (k - r) (shiftedCascade a r) := by
  let mid : Fin k := ⟨r - 1, by omega⟩; rw [macaulayCascadeShadowSum_def, sum_fin_split_at hrk.le]
  have hpre : ∑ i ∈ Finset.univ with i.val < r, (if r ≤ i.val + 1 ∧ i.val + 1 ≤ a i then
      (a i).choose (i.val + 1 - r) else 0) = if r ≤ a mid then 1 else 0 := by
    rw [sum_eq_single mid (fun i hi hne ↦ by
      have := (mem_filter.mp hi).2; have := Fin.val_ne_of_ne hne
      dsimp [mid] at this; split_ifs <;> omega)
      (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ _, by dsimp [mid]; omega⟩) h)]
    have hm : mid.val + 1 = r := by dsimp [mid]; omega
    split_ifs <;> first | omega | (rw [hm, Nat.sub_self, Nat.choose_zero_right])
  rw [hpre, Nat.macaulayBinomVal_def]; congr 1; refine sum_congr rfl fun j _ ↦ ?_
  dsimp only [shiftedCascade]; by_cases h : j.val + r + 1 ≤ a ⟨j.val + r, by omega⟩
  · simp [h, show r ≤ j.val + r + 1 by omega, show j.val + r + 1 - r = j.val + 1 by omega]
  · simp [h]

/-- Equality between `macaulayIterShadow k r c` and `macaulayCascadeShadowSum`. -/
theorem macaulayIterShadow_eq_macaulayCascadeShadowSum {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k)
    (c : ℕ) :
    macaulayIterShadow k r c = macaulayCascadeShadowSum (Nat.macaulayCascade k c) r := by
  let a := Nat.macaulayCascade k c; have ha : StrictMono a := Nat.strictMono_macaulayCascade k c
  have hca : Nat.macaulayBinomVal k a = c := Nat.macaulayBinomVal_macaulayCascade hk c
  induction r with
  | zero =>
    conv_lhs => rw [macaulayIterShadow_zero, ← hca, Nat.macaulayBinomVal_def]
    rw [macaulayCascadeShadowSum_def]; refine sum_congr rfl fun i _ ↦ ?_; dsimp only [a]
    split_ifs <;> first | (rw [Nat.sub_zero]) | exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
    rw [macaulayIterShadow_succ, ih (by omega)]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · conv_lhs =>
        rw [Nat.sub_zero, ← ih (by omega), macaulayIterShadow_zero, Nat.macaulayShadow_def]
      rw [macaulayCascadeShadowSum_def]; refine sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> first | omega | (rw [show i.val + 1 - (0 + 1) = i.val by omega])
    · have hd : 1 ≤ k - r := by omega
      have hb_mono := shiftedCascade_strictMono ha r
      have hcas_b := Nat.eq_macaulayCascade_of_strictMono hb_mono
      have hsuf_eq : ∑ j : Fin (k - r), (if j.val + 1 ≤ shiftedCascade a r j then
          (shiftedCascade a r j).choose j.val else 0) = macaulayCascadeShadowSum a (r + 1) := by
        conv_rhs => rw [macaulayCascadeShadowSum_def, sum_fin_split_at (by omega : r ≤ k),
          sum_eq_zero (fun i hi ↦ by have := (mem_filter.mp hi).2; split_ifs <;> omega), zero_add]
        refine sum_congr rfl fun j _ ↦ ?_; dsimp only [shiftedCascade]
        by_cases hj : j.val + r + 1 ≤ a ⟨j.val + r, by omega⟩
        · simp [hj, show j.val + 1 ≤ a ⟨j.val + r, by omega⟩ by omega,
            show r + 1 ≤ j.val + r + 1 by omega, show j.val + r + 1 - (r + 1) = j.val by omega]
        · simp [hj, show ¬ j.val + 1 ≤ j.val by omega]
      rw [macaulayCascadeShadowSum_shift a hr_pos (by omega)]
      by_cases ha_mid : r ≤ a ⟨r - 1, by omega⟩
      · have hb0 : 2 ≤ shiftedCascade a r ⟨0, hd⟩ := by
          have hs := strictMono_le_add_sub ha (Fin.le_def.mpr (by dsimp; omega) :
            (⟨r - 1, by omega⟩ : Fin k) ≤ ⟨0 + r, by omega⟩)
          have ha0 : (⟨0 + r, by omega⟩ : Fin k).val + 1 ≤ a ⟨0 + r, by omega⟩ := by
            dsimp only at hs ⊢; omega
          dsimp only [shiftedCascade]; simp only [ha0, ↓reduceIte]; dsimp only at ha0; omega
        simp only [ha_mid, ↓reduceIte]
        rw [add_comm 1, macaulayShadow_macaulayBinomVal_add_one (k - r) hd _ hb_mono hb0,
          Nat.macaulayShadow_def, hcas_b, hsuf_eq]
      · simp only [ha_mid, ↓reduceIte, zero_add, Nat.macaulayShadow_def, hcas_b, hsuf_eq]; rfl

/-- **Iterated numerical Kruskal--Katona theorem**: `macaulayIterShadow k r #ℱ ≤ #(∂^[r] ℱ)`. -/
theorem macaulayIterShadow_card_le_card_shadow_iterate {n k r : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hr : r ≤ k) :
    macaulayIterShadow k r #ℱ ≤ #(∂^[r] ℱ) := by
  induction r with | zero => simp | succ r ih =>
    rw [macaulayIterShadow_succ, Function.iterate_succ_apply']
    exact (Nat.macaulayShadow_mono (k - r) (ih (by omega))).trans
      (Finset.macaulayShadow_card_le_card_shadow (by omega : 1 ≤ k - r) hℱ.shadow_iterate)

/-- The `r`-th iterated shadow of a `k`-uniform family consists of all `(k - r)`-subsets
contained in at least one member of `ℱ`. -/
theorem shadow_iterate_eq_filter_subset {n k r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hr : r ≤ k) :
    ∂^[r] ℱ = Finset.univ.filter fun X ↦ X.card = k - r ∧ ∃ F ∈ ℱ, X ⊆ F := by
  ext X; simp only [mem_shadow_iterate_iff_exists_mem_card_add, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨F, hF, hXF, _⟩ ↦ ⟨by have := hℱ hF; omega, F, hF, hXF⟩,
    fun ⟨_, F, hF, hXF⟩ ↦ ⟨F, hF, hXF, by have := hℱ hF; omega⟩⟩

/-- **Theorem `\ref{thm:KrKa}`** (canonical cascade form):
`macaulayCascadeShadowSum (Nat.macaulayCascade k #ℱ) r ≤ #(∂^[r] ℱ)`. -/
theorem card_shadow_iterate_ge_macaulayCascade {n k r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hr : r ≤ k) :
    macaulayCascadeShadowSum (Nat.macaulayCascade k #ℱ) r ≤ #(∂^[r] ℱ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [macaulayCascadeShadowSum_def]
  · rw [← macaulayIterShadow_eq_macaulayCascadeShadowSum hk hr #ℱ]
    exact macaulayIterShadow_card_le_card_shadow_iterate hℱ hr

/-- **Theorem `\ref{thm:KrKa}`** (`condsperner.tex:215-224`): given a `StrictMono` `k`-cascade
of `#ℱ`, `macaulayCascadeShadowSum a r ≤ #(∂^[r] ℱ)`. -/
theorem kruskalKatona_iterated {n k r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hr : r ≤ k) {a : Fin k → ℕ} (ha : StrictMono a)
    (hcard : Nat.macaulayBinomVal k a = #ℱ) : macaulayCascadeShadowSum a r ≤ #(∂^[r] ℱ) :=
  (by rw [← hcard, Nat.eq_macaulayCascade_of_strictMono ha] : Nat.macaulayCascade k #ℱ = a) ▸
    card_shadow_iterate_ge_macaulayCascade hℱ hr

/-- Set-filter formulation of `Theorem \ref{thm:KrKa}` (`condsperner.tex:215-224`). -/
theorem card_filter_subset_ge_macaulayCascade {n k r : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hr : r ≤ k) {a : Fin k → ℕ} (ha : StrictMono a)
    (hcard : Nat.macaulayBinomVal k a = #ℱ) : macaulayCascadeShadowSum a r ≤
      (Finset.univ.filter fun X : Finset (Fin n) ↦ X.card = k - r ∧ ∃ F ∈ ℱ, X ⊆ F).card := by
  rw [← shadow_iterate_eq_filter_subset hℱ hr]; exact kruskalKatona_iterated hℱ hr ha hcard

end IteratedKruskalKatona

/-! ### 2. Optimal Disconnected Families, Splits, and Complementation Duality -/

section OptimalAndSplit

/-- A disconnected family $\mathcal{F} \subseteq 2^{[n]}$ is *optimal* if adding any set
$X \notin \mathcal{F}$ makes $G_{\mathcal{F} \cup \{X\}}$ connected. -/
def IsOptimalDisconnected {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  IsDisconnected ℱ ∧ ∀ X ∉ ℱ, ¬ IsDisconnected (insert X ℱ)

/-- Definitional expansion of `IsOptimalDisconnected`. -/
theorem isOptimalDisconnected_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsOptimalDisconnected ℱ = (IsDisconnected ℱ ∧ ∀ X ∉ ℱ, ¬ IsDisconnected (insert X ℱ)) := by
  rw [IsOptimalDisconnected]

@[simp, grind =]
theorem isOptimalDisconnected_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))} :
    IsOptimalDisconnected ℱ ↔ IsDisconnected ℱ ∧ ∀ X ∉ ℱ, ¬ IsDisconnected (insert X ℱ) := by
  rw [isOptimalDisconnected_def]

/-- A partition $(\mathcal{A}, \mathcal{B})$ of $\mathcal{F}$ into two nonempty parts with no
comparable pairs between $\mathcal{A}$ and $\mathcal{B}$. -/
def IsSplit {n : ℕ} (ℱ 𝒜 ℬ : Finset (Finset (Fin n))) : Prop :=
  𝒜.Nonempty ∧ ℬ.Nonempty ∧ 𝒜 ∪ ℬ = ℱ ∧ Disjoint 𝒜 ℬ ∧
    ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (A ⊆ B) ∧ ¬ (B ⊆ A)

/-- Definitional expansion of `IsSplit`. -/
theorem isSplit_def {n : ℕ} (ℱ 𝒜 ℬ : Finset (Finset (Fin n))) :
    IsSplit ℱ 𝒜 ℬ = (𝒜.Nonempty ∧ ℬ.Nonempty ∧ 𝒜 ∪ ℬ = ℱ ∧ Disjoint 𝒜 ℬ ∧
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (A ⊆ B) ∧ ¬ (B ⊆ A)) := by
  rw [IsSplit]

@[simp, grind =]
theorem isSplit_iff {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} :
    IsSplit ℱ 𝒜 ℬ ↔ 𝒜.Nonempty ∧ ℬ.Nonempty ∧ 𝒜 ∪ ℬ = ℱ ∧ Disjoint 𝒜 ℬ ∧
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (A ⊆ B) ∧ ¬ (B ⊆ A) := by
  rw [isSplit_def]

/-- Symmetry of a split `(𝒜, ℬ)`. -/
theorem IsSplit.symm {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} (h : IsSplit ℱ 𝒜 ℬ) :
    IsSplit ℱ ℬ 𝒜 :=
  let ⟨hA, hB, hunion, hdisj, hnocmp⟩ := isSplit_iff.mp h
  isSplit_iff.mpr ⟨hB, hA, union_comm 𝒜 ℬ ▸ hunion, hdisj.symm,
    fun B hBm A hAm ↦ ⟨(hnocmp A hAm B hBm).2, (hnocmp A hAm B hBm).1⟩⟩

private lemma card_le_n {n : ℕ} (X : Finset (Fin n)) : X.card ≤ n :=
  (card_le_univ X).trans_eq (card_fin n)

private lemma not_isDisconnected_of_exists_universal {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (h0 : ∃ U ∈ ℱ, ∀ X ∈ ℱ, U ⊆ X ∨ X ⊆ U) : ¬ IsDisconnected ℱ := by
  rw [isDisconnected_iff]; push Not; obtain ⟨U, hU, hcmp⟩ := h0
  have hr : ∀ z : ↥ℱ, (compGraph ℱ).Reachable ⟨U, hU⟩ z := fun z ↦
    if hz : z = ⟨U, hU⟩ then hz ▸ SimpleGraph.Reachable.refl _
    else SimpleGraph.Adj.reachable (compGraph_adj_iff.mpr ⟨Ne.symm hz, hcmp z.1 z.2⟩)
  exact fun x y ↦ (hr x).symm.trans (hr y)

/-- No disconnected family contains `∅`. -/
theorem empty_notMem_of_isDisconnected {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) : (∅ : Finset (Fin n)) ∉ ℱ := fun h0 ↦
  not_isDisconnected_of_exists_universal ⟨∅, h0, fun _ _ ↦ Or.inl (empty_subset _)⟩ hℱ

/-- No disconnected family contains `Finset.univ`. -/
theorem univ_notMem_of_isDisconnected {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) : (Finset.univ : Finset (Fin n)) ∉ ℱ := fun hu ↦
  not_isDisconnected_of_exists_universal ⟨Finset.univ, hu, fun _ _ ↦ Or.inr (subset_univ _)⟩ hℱ

/-- Any disconnected family in $2^{[n]}$ forces $n \ge 2$. -/
theorem two_le_of_isDisconnected {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) : 2 ≤ n := by
  obtain ⟨x, _, _⟩ := isDisconnected_iff.mp hℱ; by_contra! hn
  have : Subsingleton (Fin n) := ⟨fun _ _ ↦ Fin.ext (by omega)⟩
  exact x.1.eq_empty_or_nonempty.elim (fun h ↦ empty_notMem_of_isDisconnected hℱ (h ▸ x.2))
    fun ⟨i, hi⟩ ↦ univ_notMem_of_isDisconnected hℱ
      ((eq_univ_of_forall fun j ↦ Subsingleton.elim j i ▸ hi) ▸ x.2)

private lemma isDisconnected_of_split_parts {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hA : 𝒜.Nonempty) (hB : ℬ.Nonempty) (hdisj : Disjoint 𝒜 ℬ)
    (hnocmp : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (A ⊆ B) ∧ ¬ (B ⊆ A)) : IsDisconnected (𝒜 ∪ ℬ) := by
  rw [isDisconnected_iff]; obtain ⟨A₀, hA₀⟩ := hA; obtain ⟨B₀, hB₀⟩ := hB
  refine ⟨⟨A₀, mem_union_left _ hA₀⟩, ⟨B₀, mem_union_right _ hB₀⟩, fun ⟨p⟩ ↦ ?_⟩
  suffices ∀ {u v : ↥(𝒜 ∪ ℬ)}, (compGraph (𝒜 ∪ ℬ)).Walk u v → u.1 ∈ 𝒜 → v.1 ∈ 𝒜 from
    disjoint_left.mp hdisj (this p hA₀) hB₀
  intro u v w hu; induction w with
  | nil => exact hu
  | @cons a b _ hab _ ih =>
    exact ih <| (mem_union.mp b.2).elim id fun hb ↦ (compGraph_adj_iff.mp hab).2.elim
      (fun h ↦ absurd h (hnocmp a.1 hu b.1 hb).1) (fun h ↦ absurd h (hnocmp a.1 hu b.1 hb).2)

private lemma not_incomparable_other_of_optimal {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {X : Finset (Fin n)} (hXn : X ∉ ℱ) :
    ¬ (∀ B ∈ ℬ, ¬ (X ⊆ B) ∧ ¬ (B ⊆ X)) := fun hnocmpB ↦ by
  rcases isSplit_iff.mp hsplit with ⟨_, hB, hunion, hdisj, hnocmp⟩
  have hcon := (isOptimalDisconnected_iff.mp hopt).2 X hXn; rw [← hunion, ← insert_union] at hcon
  refine hcon (isDisconnected_of_split_parts (insert_nonempty X 𝒜) hB
    (disjoint_insert_left.mpr ⟨fun hXB ↦ hXn (hunion ▸ mem_union_right _ hXB), hdisj⟩) ?_)
  rintro A' hA' B hB'; rcases mem_insert.mp hA' with rfl | hAm
  exacts [hnocmpB B hB', hnocmp A' hAm B hB']

/-- Any disconnected family extends to an optimal disconnected family. -/
theorem exists_optimalDisconnected_superset {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) :
    ∃ ℱ' : Finset (Finset (Fin n)), ℱ ⊆ ℱ' ∧ IsOptimalDisconnected ℱ' := by
  classical
  obtain ⟨ℱ', hℱ'mem, hmax⟩ := exists_max_image
    (Finset.univ.filter fun 𝒢 : Finset (Finset (Fin n)) ↦ ℱ ⊆ 𝒢 ∧ IsDisconnected 𝒢) Finset.card
    ⟨ℱ, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hℱ⟩⟩
  obtain ⟨hsub, hdis⟩ := (mem_filter.mp hℱ'mem).2
  exact ⟨ℱ', hsub, isOptimalDisconnected_iff.mpr ⟨hdis, fun X hXn hins ↦ by
    have hle := hmax (insert X ℱ')
      (mem_filter.mpr ⟨mem_univ _, hsub.trans (subset_insert _ _), hins⟩)
    rw [card_insert_of_notMem hXn] at hle; omega⟩⟩

/-- Any disconnected family admits a split `(𝒜, ℬ)` from a component and its complement. -/
theorem exists_isSplit_of_isDisconnected {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) : ∃ 𝒜 ℬ : Finset (Finset (Fin n)), IsSplit ℱ 𝒜 ℬ := by
  obtain ⟨x, y, hxy⟩ := isDisconnected_iff.mp hℱ
  let C := (compGraph ℱ).connectedComponentMk x; let 𝒜 := compFinset ℱ C; let ℬ := ℱ \ 𝒜
  have hyB : y.1 ∈ ℬ := mem_sdiff.mpr ⟨y.2, fun hyA ↦ hxy (SimpleGraph.ConnectedComponent.exact
    (by have hc := (mem_compFinset_iff.mp hyA).2; rw [Subtype.coe_eta] at hc; exact hc.symm))⟩
  have hnocmp : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (A ⊆ B) ∧ ¬ (B ⊆ A) := fun A hAm B hBm ↦ by
    obtain ⟨hAF, hAC⟩ := mem_compFinset_iff.mp hAm; obtain ⟨hBF, hBnA⟩ := mem_sdiff.mp hBm
    have hne : (⟨A, hAF⟩ : ↥ℱ) ≠ ⟨B, hBF⟩ := fun h ↦ hBnA (Subtype.mk.inj h ▸ hAm)
    constructor <;> intro hsub <;> exact hBnA (mem_compFinset_iff.mpr ⟨hBF,
      (SimpleGraph.ConnectedComponent.sound (compGraph_adj_iff.mpr
        ⟨hne, by first | exact Or.inl hsub | exact Or.inr hsub⟩).reachable).symm.trans hAC⟩)
  exact ⟨𝒜, ℬ, isSplit_iff.mpr ⟨compFinset_nonempty ℱ C, ⟨y.1, hyB⟩,
    union_sdiff_of_subset (compFinset_subset ℱ C), disjoint_sdiff_self_right, hnocmp⟩⟩

/-- Every set outside an optimal disconnected family with split `(𝒜, ℬ)` is comparable to at least
one member of `𝒜` and at least one member of `ℬ`. -/
theorem IsOptimalDisconnected.mem_closures_of_notMem {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {X : Finset (Fin n)}
    (hX : X ∉ ℱ) :
    X ∈ (upClosure 𝒜 ∪ downClosure 𝒜) ∩ (upClosure ℬ ∪ downClosure ℬ) := by
  have mk : ∀ {𝒜' ℬ'}, IsSplit ℱ 𝒜' ℬ' → X ∈ upClosure 𝒜' ∪ downClosure 𝒜' := fun hsp ↦ by
    have h := not_incomparable_other_of_optimal hopt hsp.symm hX; push Not at h
    obtain ⟨A, hAm, hAX⟩ := h
    exact (em (X ⊆ A)).elim (fun hc ↦ mem_union_right _ (mem_downClosure_iff.mpr ⟨A, hAm, hc⟩))
      (fun hc ↦ mem_union_left _ (mem_upClosure_iff.mpr ⟨A, hAm, hAX hc⟩))
  exact mem_inter.mpr ⟨mk hsplit, mk hsplit.symm⟩

private lemma upClosure_compls {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    upClosure (𝒜ᶜˢ) = (downClosure 𝒜)ᶜˢ := by
  ext X; simp only [mem_upClosure_iff, mem_compls, mem_downClosure_iff]
  exact ⟨fun ⟨A, hA, hAX⟩ ↦ ⟨Aᶜ, hA, by simpa using compl_subset_compl.mpr hAX⟩,
    fun ⟨A, hA, hXA⟩ ↦ ⟨Aᶜ, by simpa using hA, by simpa using compl_subset_compl.mpr hXA⟩⟩

private lemma downClosure_compls {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    downClosure (𝒜ᶜˢ) = (upClosure 𝒜)ᶜˢ := by
  simpa only [compls_compls] using (congrArg Finset.compls (upClosure_compls (𝒜ᶜˢ))).symm

private lemma fPlus_compls {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    fPlus (𝒜ᶜˢ) (ℬᶜˢ) = (fMinus 𝒜 ℬ)ᶜˢ := by
  ext F
  simp only [mem_fPlus_iff, mem_compls, mem_fMinus_iff, mem_union, downClosure_compls, not_or]
  exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, fun F' hlt ↦ by
      simpa using hm F'ᶜ (by simpa using compl_lt_compl_iff_lt.mpr hlt)⟩,
    fun ⟨h, hm⟩ ↦ ⟨h, fun F' hlt ↦ by simpa using hm F'ᶜ (compl_lt_compl_iff_lt.mpr hlt)⟩⟩

private lemma fMinus_compls {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    fMinus (𝒜ᶜˢ) (ℬᶜˢ) = (fPlus 𝒜 ℬ)ᶜˢ := by
  simpa only [compls_compls] using (congrArg Finset.compls (fPlus_compls (𝒜ᶜˢ) (ℬᶜˢ))).symm

private lemma isDisconnected_compls_iff {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsDisconnected (ℱᶜˢ) ↔ IsDisconnected ℱ := by
  let φ : compGraph ℱ ≃g compGraph (ℱᶜˢ) :=
    ⟨⟨fun x ↦ ⟨x.1ᶜ, mem_compls.mpr (by simp)⟩, fun x ↦ ⟨x.1ᶜ, mem_compls.mp x.2⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (compl_compl _), fun ⟨_, _⟩ ↦ Subtype.ext (compl_compl _)⟩,
      fun {a b} ↦ by rw [compGraph_adj_iff, compGraph_adj_iff]; simp [or_comm]⟩
  rw [isDisconnected_iff, isDisconnected_iff]
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨φ.symm x, φ.symm y, fun hr ↦ h (by simpa using hr.map φ.toHom)⟩,
    fun ⟨x, y, h⟩ ↦ ⟨φ x, φ y, fun hr ↦ h (by simpa using hr.map φ.symm.toHom)⟩⟩

private lemma isOptimalDisconnected_compls {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) : IsOptimalDisconnected (ℱᶜˢ) := by
  rw [isOptimalDisconnected_iff] at hopt ⊢
  refine ⟨(isDisconnected_compls_iff ℱ).mpr hopt.1, fun X hX hins ↦ ?_⟩
  rw [show insert X (ℱᶜˢ) = (insert Xᶜ ℱ)ᶜˢ by ext Y; simp [mem_compls, compl_inj_iff],
    isDisconnected_compls_iff] at hins
  exact hopt.2 Xᶜ (fun hXc ↦ hX (mem_compls.mpr hXc)) hins

private lemma isSplit_compls {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) : IsSplit (ℱᶜˢ) (𝒜ᶜˢ) (ℬᶜˢ) := by
  rcases isSplit_iff.mp hsplit with ⟨hA, hB, hunion, hdisj, hnocmp⟩
  refine isSplit_iff.mpr ⟨hA.compls, hB.compls, by rw [← compls_union, hunion],
    disjoint_left.mpr fun _ h1 h2 ↦ disjoint_left.mp hdisj (mem_compls.mp h1) (mem_compls.mp h2),
    fun A hA B hB ↦ ?_⟩
  simpa [compl_subset_compl] using And.symm (hnocmp Aᶜ (mem_compls.mp hA) Bᶜ (mem_compls.mp hB))

end OptimalAndSplit

/-! ### 3. Closure Properties, Exclusion Lemma, and Key Lemma -/

section ClosureAndKeyLemma

/-- **Fact `\ref{AB}`** (`condsperner.tex:915-922`), part 1:
$\partial^+(\mathcal{A}) \cap \partial^-(\mathcal{A}) = \mathcal{A}$. -/
theorem upClosure_inter_downClosure_eq {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    upClosure 𝒜 ∩ downClosure 𝒜 = 𝒜 := by
  rcases isSplit_iff.mp hsplit with ⟨_, _, hunion, _, hnocmp⟩
  ext X; simp only [mem_inter, mem_upClosure_iff, mem_downClosure_iff]
  refine ⟨fun ⟨⟨A₁, hA₁, h1⟩, ⟨A₂, hA₂, h2⟩⟩ ↦ ?_,
    fun hXA ↦ ⟨⟨X, hXA, Subset.rfl⟩, ⟨X, hXA, Subset.rfl⟩⟩⟩
  by_cases hXF : X ∈ ℱ
  · rw [← hunion, mem_union] at hXF; exact hXF.elim id fun hXB ↦ absurd h1 (hnocmp A₁ hA₁ X hXB).1
  · exfalso; exact not_incomparable_other_of_optimal hopt hsplit hXF fun B hBm ↦
      ⟨fun hXB ↦ (hnocmp A₁ hA₁ B hBm).1 (h1.trans hXB),
        fun hBX ↦ (hnocmp A₂ hA₂ B hBm).2 (hBX.trans h2)⟩

/-- **Fact `\ref{AB}`** (`condsperner.tex:915-922`), part 1 for $\mathcal{B}$. -/
theorem upClosure_inter_downClosure_eq_right {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    upClosure ℬ ∩ downClosure ℬ = ℬ := upClosure_inter_downClosure_eq hopt hsplit.symm

/-- **Fact `\ref{AB}`** (`condsperner.tex:915-922`), part 2:
$\partial^+(\mathcal{A})$ and $\partial^-(\mathcal{B})$ are disjoint. -/
theorem disjoint_upClosure_downClosure {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) : Disjoint (upClosure 𝒜) (downClosure ℬ) :=
  disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨A, hA, hAX⟩ := mem_upClosure_iff.mp h1; let ⟨B, hB, hXB⟩ := mem_downClosure_iff.mp h2
    ((isSplit_iff.mp hsplit).2.2.2.2 A hA B hB).1 (hAX.trans hXB)

/-- **Fact `\ref{AB}`** (`condsperner.tex:915-922`), part 2 symmetric form. -/
theorem disjoint_downClosure_upClosure {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) : Disjoint (downClosure 𝒜) (upClosure ℬ) :=
  (disjoint_upClosure_downClosure hsplit.symm).symm

/-- **Fact `\ref{F+F-}`** (`condsperner.tex:962-968`), part 1:
supersets of elements of $\mathcal{F}^+$ do not belong to $\mathcal{F}$. -/
theorem notMem_of_mem_fPlus_subset {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) {F X : Finset (Fin n)} (hF : F ∈ fPlus 𝒜 ℬ) (hFX : F ⊆ X) :
    X ∉ ℱ := fun hXF ↦ (mem_fPlus_iff.mp hF).1 <|
  (mem_union.mp ((isSplit_iff.mp hsplit).2.2.1 ▸ hXF)).elim
    (fun h ↦ mem_union_left _ (mem_downClosure_iff.mpr ⟨X, h, hFX⟩))
    (fun h ↦ mem_union_right _ (mem_downClosure_iff.mpr ⟨X, h, hFX⟩))

/-- **Fact `\ref{F+F-}`** (`condsperner.tex:962-968`), part 2:
subsets of elements of $\mathcal{F}^-$ do not belong to $\mathcal{F}$. -/
theorem notMem_of_mem_fMinus_subset {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) {F X : Finset (Fin n)} (hF : F ∈ fMinus 𝒜 ℬ) (hXF : X ⊆ F) :
    X ∉ ℱ := fun hXFmem ↦ (mem_fMinus_iff.mp hF).1 <|
  (mem_union.mp ((isSplit_iff.mp hsplit).2.2.1 ▸ hXFmem)).elim
    (fun h ↦ mem_union_left _ (mem_upClosure_iff.mpr ⟨X, h, hXF⟩))
    (fun h ↦ mem_union_right _ (mem_upClosure_iff.mpr ⟨X, h, hXF⟩))

/-- **Lemma `\ref{final lemma}`** (`condsperner.tex:972-982`), disjointness part:
$\partial^+(\mathcal{F}^+) \cap \partial^-(\mathcal{F}^-) = \emptyset$. -/
theorem disjoint_upClosure_fPlus_downClosure_fMinus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    Disjoint (upClosure (fPlus 𝒜 ℬ)) (downClosure (fMinus 𝒜 ℬ)) := disjoint_left.mpr fun _ h1 h2 ↦
  let ⟨_, hF₁, hF₁X⟩ := mem_upClosure_iff.mp h1
  let ⟨_, hF₂, hXF₂⟩ := mem_downClosure_iff.mp h2
  (mem_union.mp (mem_inter.mp (hopt.mem_closures_of_notMem hsplit
    (notMem_of_mem_fPlus_subset hsplit hF₁ hF₁X))).1).elim
    (fun hup ↦ let ⟨A, hAm, hAX⟩ := mem_upClosure_iff.mp hup
      (mem_fMinus_iff.mp hF₂).1 (mem_union_left _ (mem_upClosure_iff.mpr ⟨A, hAm, hAX.trans hXF₂⟩)))
    (fun hdn ↦ let ⟨A, hAm, hXA⟩ := mem_downClosure_iff.mp hdn
      (mem_fPlus_iff.mp hF₁).1
        (mem_union_left _ (mem_downClosure_iff.mpr ⟨A, hAm, hF₁X.trans hXA⟩)))

/-- Safe additive version of **Lemma `\ref{final lemma}`** (`condsperner.tex:972-982`):
$|\partial^+(\mathcal{F}^+)| + |\partial^-(\mathcal{F}^-)| + |\mathcal{F}| \le 2^n$. -/
theorem card_upClosure_fPlus_add_card_downClosure_fMinus_add_card_le {n : ℕ}
    {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    (upClosure (fPlus 𝒜 ℬ)).card + (downClosure (fMinus 𝒜 ℬ)).card + ℱ.card ≤ 2 ^ n := by
  have h12 := disjoint_upClosure_fPlus_downClosure_fMinus hopt hsplit
  have h13 : Disjoint (upClosure (fPlus 𝒜 ℬ)) ℱ := disjoint_left.mpr fun _ hX hXF ↦
    let ⟨_, hF, hFX⟩ := mem_upClosure_iff.mp hX; notMem_of_mem_fPlus_subset hsplit hF hFX hXF
  have h23 : Disjoint (downClosure (fMinus 𝒜 ℬ)) ℱ := disjoint_left.mpr fun _ hX hXF ↦
    let ⟨_, hF, hXF'⟩ := mem_downClosure_iff.mp hX; notMem_of_mem_fMinus_subset hsplit hF hXF' hXF
  have hc : (upClosure (fPlus 𝒜 ℬ) ∪ downClosure (fMinus 𝒜 ℬ) ∪ ℱ).card ≤ 2 ^ n :=
    (card_le_univ _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩),
    card_union_of_disjoint h12] at hc

/-- **Lemma `\ref{final lemma}`** (`condsperner.tex:972-982`):
$|\mathcal{F}| \le 2^n - |\partial^+(\mathcal{F}^+)| - |\partial^-(\mathcal{F}^-)|$. -/
theorem card_le_sub_upClosure_fPlus_sub_downClosure_fMinus {n : ℕ}
    {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    ℱ.card ≤ 2 ^ n - (upClosure (fPlus 𝒜 ℬ)).card - (downClosure (fMinus 𝒜 ℬ)).card := by
  have h := card_upClosure_fPlus_add_card_downClosure_fMinus_add_card_le hopt hsplit; omega

private lemma fPlus_nonempty_aux {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) : (fPlus 𝒜 ℬ).Nonempty := by
  have hdis := (isOptimalDisconnected_iff.mp hopt).1; have hunion := (isSplit_iff.mp hsplit).2.2.1
  let S := Finset.univ.filter fun X : Finset (Fin n) ↦ X ∉ downClosure 𝒜 ∪ downClosure ℬ
  have hu : (Finset.univ : Finset (Fin n)) ∈ S := mem_filter.mpr ⟨mem_univ _, fun h ↦
    univ_notMem_of_isDisconnected hdis <| hunion ▸ (mem_union.mp h).elim
      (fun hA ↦ let ⟨A, hAm, hsub⟩ := mem_downClosure_iff.mp hA
        mem_union_left _ (univ_subset_iff.mp hsub ▸ hAm))
      (fun hB ↦ let ⟨B, hBm, hsub⟩ := mem_downClosure_iff.mp hB
        mem_union_right _ (univ_subset_iff.mp hsub ▸ hBm))⟩
  obtain ⟨F, hFm, hmin⟩ := exists_min_image S Finset.card ⟨_, hu⟩
  exact ⟨F, mem_fPlus_iff.mpr ⟨(mem_filter.mp hFm).2, fun F' hss ↦ by
    by_contra hF'n; exact (card_lt_card hss).not_ge (hmin F' (mem_filter.mpr ⟨mem_univ _, hF'n⟩))⟩⟩

/-- **Claim** (`condsperner.tex:986-1000`): both $\mathcal{F}^+$ and $\mathcal{F}^-$ are nonempty.
-/
theorem fPlus_nonempty_and_fMinus_nonempty {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    (fPlus 𝒜 ℬ).Nonempty ∧ (fMinus 𝒜 ℬ).Nonempty := by
  refine ⟨fPlus_nonempty_aux hopt hsplit, ?_⟩
  obtain ⟨F, hF⟩ := fPlus_nonempty_aux (isOptimalDisconnected_compls hopt) (isSplit_compls hsplit)
  rw [fPlus_compls, mem_compls] at hF; exact ⟨Fᶜ, hF⟩

private lemma card_downLayer {n : ℕ} {F : Finset (Fin n)} (hF : 1 ≤ F.card) :
    (downLayer F).card = F.card := by
  rw [downLayer_def, card_powersetCard, ← Nat.choose_symm (Nat.sub_le _ _),
    show F.card - (F.card - 1) = 1 by omega, Nat.choose_one_right]

private lemma one_le_card_of_mem_fPlus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) {F : Finset (Fin n)} (hF : F ∈ fPlus 𝒜 ℬ) : 1 ≤ F.card :=
  card_pos.mpr (nonempty_iff_ne_empty.mpr fun h0 ↦ let ⟨A, hAm⟩ := (isSplit_iff.mp hsplit).1
    (mem_fPlus_iff.mp hF).1
      (mem_union_left _ (mem_downClosure_iff.mpr ⟨A, hAm, h0 ▸ empty_subset A⟩)))

/-- **Claim `\ref{one in A one in B}`** (`condsperner.tex:1011-1018`):
$\partial(F)$ meets both $\partial^-(\mathcal{A}) \setminus \partial^-(\mathcal{B})$ and
$\partial^-(\mathcal{B}) \setminus \partial^-(\mathcal{A})$ for $F \in \mathcal{F}^+$. -/
theorem downLayer_inter_sdiff_nonempty_of_mem_fPlus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {F : Finset (Fin n)}
    (hF : F ∈ fPlus 𝒜 ℬ) :
    (downLayer F ∩ (downClosure 𝒜 \ downClosure ℬ)).Nonempty ∧
      (downLayer F ∩ (downClosure ℬ \ downClosure 𝒜)).Nonempty := by
  have hF_prop := mem_fPlus_iff.mp hF; have hF_pos := one_le_card_of_mem_fPlus hsplit hF
  have hunion := (isSplit_iff.mp hsplit).2.2.1
  have h_not_sub : ∀ {𝒜' ℬ' : Finset (Finset (Fin n))}, IsSplit ℱ 𝒜' ℬ' →
      ¬ (downLayer F ⊆ downClosure 𝒜') := fun {𝒜' ℬ'} hsp' hsub ↦ by
    have hunion' := (isSplit_iff.mp hsp').2.2.1
    have hFn : F ∉ ℱ := notMem_of_mem_fPlus_subset hsplit hF Subset.rfl
    refine not_incomparable_other_of_optimal hopt hsp' hFn fun B hBm ↦ ⟨fun hFB ↦ ?_, fun hBF ↦ ?_⟩
    · exact hF_prop.1 ((mem_union.mp (hunion ▸ (hunion' ▸ mem_union_right _ hBm))).elim
        (fun h ↦ mem_union_left _ (mem_downClosure_iff.mpr ⟨B, h, hFB⟩))
        (fun h ↦ mem_union_right _ (mem_downClosure_iff.mpr ⟨B, h, hFB⟩)))
    · have hBneF : B ≠ F := fun heq ↦ hFn (heq ▸ hunion' ▸ mem_union_right _ hBm)
      have hBlt : B.card ≤ F.card - 1 := by have := card_lt_card (lt_of_le_of_ne hBF hBneF); omega
      obtain ⟨F', hBF', hF'F, hF'c⟩ := exists_subsuperset_card_eq hBF hBlt (Nat.sub_le _ _)
      exact disjoint_left.mp (disjoint_downClosure_upClosure hsp')
        (hsub (mem_downLayer_iff.mpr ⟨hF'F, hF'c⟩)) (mem_upClosure_iff.mpr ⟨B, hBm, hBF'⟩)
  obtain ⟨F₁, hF₁L, hF₁nB⟩ := not_subset.mp (h_not_sub hsplit.symm)
  obtain ⟨F₂, hF₂L, hF₂nA⟩ := not_subset.mp (h_not_sub hsplit)
  have hss : ∀ {X}, X ∈ downLayer F → X ⊂ F := fun hX ↦ Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_downLayer_iff.mp hX).1, fun h ↦ by have := (mem_downLayer_iff.mp hX).2; subst h; omega⟩
  exact ⟨⟨F₁, mem_inter.mpr ⟨hF₁L, mem_sdiff.mpr
      ⟨(mem_union.mp (hF_prop.2 F₁ (hss hF₁L))).resolve_right hF₁nB, hF₁nB⟩⟩⟩,
    ⟨F₂, mem_inter.mpr ⟨hF₂L, mem_sdiff.mpr
      ⟨(mem_union.mp (hF_prop.2 F₂ (hss hF₂L))).resolve_left hF₂nA, hF₂nA⟩⟩⟩⟩

/-- Every $F \in \mathcal{F}^+$ satisfies $|F| \ge 2$. -/
theorem two_le_card_of_mem_fPlus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {F : Finset (Fin n)}
    (hF : F ∈ fPlus 𝒜 ℬ) : 2 ≤ F.card := by
  obtain ⟨⟨F₁, hF₁⟩, ⟨F₂, hF₂⟩⟩ := downLayer_inter_sdiff_nonempty_of_mem_fPlus hopt hsplit hF
  have hne : F₁ ≠ F₂ := fun h ↦
    (mem_sdiff.mp (mem_inter.mp hF₁).2).2 (h ▸ (mem_sdiff.mp (mem_inter.mp hF₂).2).1)
  have h1 := one_lt_card.mpr ⟨F₁, (mem_inter.mp hF₁).1, F₂, (mem_inter.mp hF₂).1, hne⟩
  rw [card_downLayer (one_le_card_of_mem_fPlus hsplit hF)] at h1; exact h1

/-- Every $F \in \mathcal{F}^-$ satisfies $|F| + 2 \le n$. -/
theorem card_le_sub_two_of_mem_fMinus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {F : Finset (Fin n)}
    (hF : F ∈ fMinus 𝒜 ℬ) : F.card + 2 ≤ n := by
  have h2 := two_le_card_of_mem_fPlus (isOptimalDisconnected_compls hopt) (isSplit_compls hsplit)
    (by rw [fPlus_compls, mem_compls, compl_compl]; exact hF)
  rw [card_compl, Fintype.card_fin] at h2; have := card_le_n F; omega

private lemma downLayer_union_eq {n : ℕ} {F F₁ F₂ : Finset (Fin n)} (h1 : F₁ ∈ downLayer F)
    (h2 : F₂ ∈ downLayer F) (hne : F₁ ≠ F₂) : F₁ ∪ F₂ = F := by
  have m1 := mem_downLayer_iff.mp h1; have m2 := mem_downLayer_iff.mp h2
  have hlt : F₁ ⊂ F₁ ∪ F₂ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, fun h ↦ hne
    (eq_of_subset_of_card_le (subset_union_right.trans h.symm.subset) (by omega)).symm⟩
  have := card_lt_card hlt; exact eq_of_subset_of_card_le (union_subset m1.1 m2.1) (by omega)

private lemma inter_card_of_mem_downLayer {n : ℕ} {F F₁ F₂ : Finset (Fin n)}
    (h1 : F₁ ∈ downLayer F) (h2 : F₂ ∈ downLayer F) (hne : F₁ ≠ F₂) :
    (F₁ ∩ F₂).card = F.card - 2 := by
  have h := card_inter_add_card_union F₁ F₂; rw [downLayer_union_eq h1 h2 hne] at h
  have := (mem_downLayer_iff.mp h1).2; have := (mem_downLayer_iff.mp h2).2; omega

private lemma subset_of_downLayer_inter_pair {n : ℕ} {F F₁ F₂ F₂' G : Finset (Fin n)}
    (h1 : F₁ ∈ downLayer F) (h2 : F₂ ∈ downLayer F) (h2' : F₂' ∈ downLayer F)
    (hne : F₂ ≠ F₂') (hs1 : F₁ ∩ F₂ ⊆ G) (hs2 : F₁ ∩ F₂' ⊆ G) : F₁ ⊆ G := fun _ hz ↦
  (mem_union.mp ((downLayer_union_eq h2 h2' hne).symm ▸ (mem_downLayer_iff.mp h1).1 hz)).elim
    (fun h ↦ hs1 (mem_inter.mpr ⟨hz, h⟩)) (fun h ↦ hs2 (mem_inter.mpr ⟨hz, h⟩))

private lemma top_subset_of_downLayer_inter_disj {n : ℕ} {F F₁ F₂ F₁' F₂' G : Finset (Fin n)}
    (h1 : F₁ ∈ downLayer F) (h2 : F₂ ∈ downLayer F) (h1' : F₁' ∈ downLayer F)
    (h2' : F₂' ∈ downLayer F) (h11' : F₁ ≠ F₁') (h12' : F₁ ≠ F₂') (h21' : F₂ ≠ F₁')
    (h22' : F₂ ≠ F₂') (hs1 : F₁ ∩ F₂ ⊆ G) (hs2 : F₁' ∩ F₂' ⊆ G) : F ⊆ G := fun z hz ↦ by
  by_cases hz1 : z ∈ F₁ ∩ F₂
  · exact hs1 hz1
  · have mk : ∀ {A B}, A ∈ downLayer F → B ∈ downLayer F → A ≠ B → z ∉ A → z ∈ B :=
      fun hA hB hne hn ↦ (mem_union.mp ((downLayer_union_eq hA hB hne).symm ▸ hz)).resolve_left hn
    exact (not_and_or.mp (mem_inter.not.mp hz1)).elim
      (fun hn ↦ hs2 (mem_inter.mpr ⟨mk h1 h1' h11' hn, mk h1 h2' h12' hn⟩))
      (fun hn ↦ hs2 (mem_inter.mpr ⟨mk h2 h1' h21' hn, mk h2 h2' h22' hn⟩))

private lemma fMinus_comm {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) : fMinus 𝒜 ℬ = fMinus ℬ 𝒜 := by
  ext F; simp only [mem_fMinus_iff, union_comm]

private lemma false_of_sdiff_sub_fMinus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {X G : Finset (Fin n)}
    (hXnB : X ∉ downClosure ℬ) (hXG : X ⊆ G) (hG : G ∈ fMinus 𝒜 ℬ) : False := by
  have hunion := (isSplit_iff.mp hsplit).2.2.1
  have hXnup : X ∉ upClosure 𝒜 ∪ upClosure ℬ := fun hm ↦ (mem_fMinus_iff.mp hG).1 (by
    rcases mem_union.mp hm with h | h <;> obtain ⟨C, hCm, hCX⟩ := mem_upClosure_iff.mp h
    exacts [mem_union_left _ (mem_upClosure_iff.mpr ⟨C, hCm, hCX.trans hXG⟩),
      mem_union_right _ (mem_upClosure_iff.mpr ⟨C, hCm, hCX.trans hXG⟩)])
  have hXnF : X ∉ ℱ := fun hm ↦ (mem_union.mp (hunion ▸ hm)).elim
    (fun h ↦ hXnup (mem_union_left _ (mem_upClosure_iff.mpr ⟨X, h, Subset.rfl⟩)))
    (fun h ↦ hXnB (mem_downClosure_iff.mpr ⟨X, h, Subset.rfl⟩))
  exact not_incomparable_other_of_optimal hopt hsplit hXnF fun B hBm ↦
    ⟨fun hXB ↦ hXnB (mem_downClosure_iff.mpr ⟨B, hBm, hXB⟩),
      fun hBX ↦ hXnup (mem_union_right _ (mem_upClosure_iff.mpr ⟨B, hBm, hBX⟩))⟩

private lemma exists_fMinus_supset_inter {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hsplit : IsSplit ℱ 𝒜 ℬ) {F X Y : Finset (Fin n)} (hXL : X ∈ downLayer F)
    (hYL : Y ∈ downLayer F) (hXA : X ∈ downClosure 𝒜) (hXnB : X ∉ downClosure ℬ)
    (hYB : Y ∈ downClosure ℬ) :
    ∃ G ∈ (fMinus 𝒜 ℬ).filter fun G ↦ F.card - 2 ≤ G.card, X ∩ Y ⊆ G := by
  classical
  have hnotup : X ∩ Y ∉ upClosure 𝒜 ∪ upClosure ℬ := fun hm ↦ (mem_union.mp hm).elim
    (fun hA' ↦ let ⟨A, hAm, hsub⟩ := mem_upClosure_iff.mp hA'
      disjoint_left.mp (disjoint_upClosure_downClosure hsplit)
        (mem_upClosure_iff.mpr ⟨A, hAm, hsub.trans inter_subset_right⟩) hYB)
    (fun hB' ↦ let ⟨B, hBm, hsub⟩ := mem_upClosure_iff.mp hB'
      disjoint_left.mp (disjoint_downClosure_upClosure hsplit) hXA
        (mem_upClosure_iff.mpr ⟨B, hBm, hsub.trans inter_subset_left⟩))
  obtain ⟨G, hGm, hGmax⟩ := exists_max_image
    (Finset.univ.filter fun G : Finset (Fin n) ↦ X ∩ Y ⊆ G ∧ G ∉ upClosure 𝒜 ∪ upClosure ℬ)
    Finset.card ⟨X ∩ Y, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hnotup⟩⟩
  obtain ⟨hsubG, hGn⟩ := (mem_filter.mp hGm).2
  refine ⟨G, mem_filter.mpr ⟨mem_fMinus_iff.mpr ⟨hGn, fun G' hss ↦ by
    by_contra hG'n; exact (card_lt_card hss).not_ge
      (hGmax G' (mem_filter.mpr ⟨mem_univ _, hsubG.trans hss.le, hG'n⟩))⟩, ?_⟩, hsubG⟩
  exact (inter_card_of_mem_downLayer hXL hYL (fun h ↦ hXnB (h ▸ hYB))) ▸ card_mono hsubG

/-- **Lemma `\ref{key lemma}`** (`condsperner.tex:1004-1007`, `1020-1054`), part 1:
for $F \in \mathcal{F}^+$, $\mathcal{F}^-$ contains at least $|F| - 1$ sets of size at least
$|F| - 2$. -/
theorem card_sub_one_le_card_fMinus_filter_of_mem_fPlus {n : ℕ} {ℱ 𝒜 ℬ : Finset (Finset (Fin n))}
    (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) {F : Finset (Fin n)}
    (hF : F ∈ fPlus 𝒜 ℬ) :
    F.card - 1 ≤ ((fMinus 𝒜 ℬ).filter fun G ↦ F.card - 2 ≤ G.card).card := by
  classical
  have hF2 := two_le_card_of_mem_fPlus hopt hsplit hF; have hF_prop := mem_fPlus_iff.mp hF
  let P₁ := downLayer F ∩ (downClosure 𝒜 \ downClosure ℬ)
  let P₂ := downLayer F ∩ (downClosure ℬ \ downClosure 𝒜)
  let P₃ := downLayer F ∩ (downClosure 𝒜 ∩ downClosure ℬ)
  obtain ⟨⟨F₁star, hF₁star⟩, ⟨_, hF₂star⟩⟩ :=
    downLayer_inter_sdiff_nonempty_of_mem_fPlus hopt hsplit hF
  have hP_sum : P₁.card + P₂.card + P₃.card = F.card := by
    have hP_u : P₁ ∪ P₂ ∪ P₃ = downLayer F := by
      ext X; simp only [P₁, P₂, P₃, mem_union, mem_inter, mem_sdiff]
      refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hL ↦ ?_⟩
      have hss : X ⊂ F := Finset.ssubset_iff_subset_ne.mpr ⟨(mem_downLayer_iff.mp hL).1,
        fun h ↦ by have := (mem_downLayer_iff.mp hL).2; subst h; omega⟩
      by_cases hA : X ∈ downClosure 𝒜 <;> by_cases hB : X ∈ downClosure ℬ
      exacts [Or.inr ⟨hL, hA, hB⟩, Or.inl (Or.inl ⟨hL, hA, hB⟩), Or.inl (Or.inr ⟨hL, hB, hA⟩),
        absurd (hF_prop.2 X hss) (by simp [hA, hB])]
    rw [← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 ↦
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_sdiff.mp (mem_inter.mp h2).2).1),
      ← card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 ↦
        let h12 := mem_inter.mp (mem_inter.mp h2).2
        (mem_union.mp h1).elim (fun h ↦ (mem_sdiff.mp (mem_inter.mp h).2).2 h12.2)
          (fun h ↦ (mem_sdiff.mp (mem_inter.mp h).2).2 h12.1)), hP_u, card_downLayer (by omega)]
  let pairs := (P₁ ×ˢ P₂) ∪ ({F₁star} ×ˢ P₃)
  have hp_ge : F.card - 1 ≤ pairs.card := by
    have h1 : 1 ≤ P₁.card := card_pos.mpr ⟨_, hF₁star⟩
    have h2 : 1 ≤ P₂.card := card_pos.mpr ⟨_, hF₂star⟩
    have hdisj : Disjoint (P₁ ×ˢ P₂) ({F₁star} ×ˢ P₃) := disjoint_left.mpr fun _ ha hb ↦
      (mem_sdiff.mp (mem_inter.mp (mem_product.mp ha).2).2).2
        (mem_inter.mp (mem_inter.mp (mem_product.mp hb).2).2).1
    have hm : P₁.card * P₂.card =
        (P₁.card - 1) * (P₂.card - 1) + (P₁.card - 1) + (P₂.card - 1) + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2]
      rw [add_mul, mul_add, one_mul, mul_one]; omega
    rw [card_union_of_disjoint hdisj, card_product, card_product, card_singleton, one_mul, hm]
    omega
  have hp_mem : ∀ p ∈ pairs, p.1 ∈ P₁ ∧ p.2 ∈ P₂ ∪ P₃ := fun p hp ↦ (mem_union.mp hp).elim
    (fun h ↦ ⟨(mem_product.mp h).1, mem_union_left _ (mem_product.mp h).2⟩)
    (fun h ↦ (mem_singleton.mp (mem_product.mp h).1) ▸
      ⟨hF₁star, mem_union_right _ (mem_product.mp h).2⟩)
  have hLB : ∀ {X}, X ∈ P₂ ∪ P₃ → X ∈ downLayer F ∧ X ∈ downClosure ℬ :=
    fun h ↦ (mem_union.mp h).elim
      (fun h' ↦ ⟨(mem_inter.mp h').1, (mem_sdiff.mp (mem_inter.mp h').2).1⟩)
      (fun h' ↦ ⟨(mem_inter.mp h').1, (mem_inter.mp (mem_inter.mp h').2).2⟩)
  have pair_good : ∀ p ∈ pairs, ∃ G ∈ (fMinus 𝒜 ℬ).filter fun G ↦ F.card - 2 ≤ G.card,
      p.1 ∩ p.2 ⊆ G := fun p hp ↦ let ⟨hp1, hp2⟩ := hp_mem p hp
    exists_fMinus_supset_inter hsplit (mem_inter.mp hp1).1 (hLB hp2).1
      (mem_sdiff.mp (mem_inter.mp hp1).2).1 (mem_sdiff.mp (mem_inter.mp hp1).2).2 (hLB hp2).2
  let f' : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) :=
    fun p ↦ if hp : p ∈ pairs then (pair_good p hp).choose else ∅
  have hf'_spec : ∀ p ∈ pairs,
      f' p ∈ ((fMinus 𝒜 ℬ).filter fun G ↦ F.card - 2 ≤ G.card) ∧ p.1 ∩ p.2 ⊆ f' p :=
    fun p hp ↦ by simp only [f', hp, ↓reduceDIte]; exact (pair_good p hp).choose_spec
  have hf'_inj : Set.InjOn f' (pairs : Set (Finset (Fin n) × Finset (Fin n))) := by
    intro p hp q hq heq; by_contra hpq
    have hGf := (mem_filter.mp (hf'_spec p hp).1).1
    have hsubp := (hf'_spec p hp).2; have hsubq := heq ▸ (hf'_spec q hq).2
    obtain ⟨hp1, hp2⟩ := hp_mem p hp; obtain ⟨hq1, hq2⟩ := hp_mem q hq
    by_cases h1eq : p.1 = q.1
    · exact false_of_sdiff_sub_fMinus hopt hsplit (mem_sdiff.mp (mem_inter.mp hp1).2).2
        (subset_of_downLayer_inter_pair (mem_inter.mp hp1).1 (hLB hp2).1 (hLB hq2).1
          (fun h ↦ hpq (Prod.ext h1eq h)) hsubp (h1eq ▸ hsubq)) hGf
    · by_cases h2eq : p.2 = q.2
      · have hp2_P₂ : p.2 ∈ P₂ := (mem_union.mp hp).elim (fun h ↦ (mem_product.mp h).2) fun h3 ↦
          absurd hq fun h ↦ (mem_union.mp h).elim
            (fun h' ↦ (mem_sdiff.mp (mem_inter.mp (mem_product.mp h').2).2).2
              (h2eq ▸ (mem_inter.mp (mem_inter.mp (mem_product.mp h3).2).2).1))
            (fun h3' ↦ h1eq ((mem_singleton.mp (mem_product.mp h3).1).trans
              (mem_singleton.mp (mem_product.mp h3').1).symm))
        exact false_of_sdiff_sub_fMinus hopt hsplit.symm (mem_sdiff.mp (mem_inter.mp hp2_P₂).2).2
          (subset_of_downLayer_inter_pair (hLB hp2).1 (mem_inter.mp hp1).1 (mem_inter.mp hq1).1
            h1eq (inter_comm p.1 p.2 ▸ hsubp) (inter_comm q.1 p.2 ▸ h2eq ▸ hsubq))
          (fMinus_comm 𝒜 ℬ ▸ hGf)
      · exact false_of_sdiff_sub_fMinus hopt hsplit (fun h ↦ hF_prop.1 (mem_union_right _ h))
          (top_subset_of_downLayer_inter_disj (mem_inter.mp hp1).1 (hLB hp2).1
            (mem_inter.mp hq1).1 (hLB hq2).1 h1eq
            (fun h ↦ (mem_sdiff.mp (mem_inter.mp hp1).2).2 (h ▸ (hLB hq2).2))
            (fun h ↦ (mem_sdiff.mp (mem_inter.mp hq1).2).2 (h ▸ (hLB hp2).2)) h2eq hsubp hsubq) hGf
  exact hp_ge.trans ((card_image_of_injOn hf'_inj).symm.trans_le
    (card_le_card (image_subset_iff.mpr fun p hp ↦ (hf'_spec p hp).1)))

/-- **Lemma `\ref{key lemma}`** (`condsperner.tex:1004-1007`), part 2 (dual via complementation):
for $F \in \mathcal{F}^-$, $\mathcal{F}^+$ contains at least $n - |F| - 1$ sets of size at most
$|F| + 2$. -/
theorem sub_card_sub_one_le_card_fPlus_filter_of_mem_fMinus {n : ℕ}
    {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ)
    {F : Finset (Fin n)} (hF : F ∈ fMinus 𝒜 ℬ) :
    n - F.card - 1 ≤ ((fPlus 𝒜 ℬ).filter fun G ↦ G.card ≤ F.card + 2).card := by
  have hF2 := card_le_sub_two_of_mem_fMinus hopt hsplit hF
  have hdual := card_sub_one_le_card_fMinus_filter_of_mem_fPlus
    (isOptimalDisconnected_compls hopt) (isSplit_compls hsplit)
    (by rw [fPlus_compls, mem_compls, compl_compl]; exact hF)
  rw [card_compl, Fintype.card_fin, fMinus_compls] at hdual
  refine hdual.trans_eq (card_bij (fun G _ ↦ Gᶜ) (fun G hG ↦ ?_)
    (fun _ _ _ _ h ↦ compl_inj_iff.mp h) (fun H hH ↦ ?_))
  · obtain ⟨hGc, _⟩ := mem_filter.mp hG; have := card_compl Gᶜ
    rw [compl_compl, Fintype.card_fin] at this; have := card_le_n Gᶜ
    exact mem_filter.mpr ⟨mem_compls.mp hGc, by omega⟩
  · obtain ⟨hHm, _⟩ := mem_filter.mp hH; have := card_le_n H
    exact ⟨Hᶜ, mem_filter.mpr ⟨mem_compls.mpr (by simpa using hHm),
      by rw [card_compl, Fintype.card_fin]; omega⟩, compl_compl H⟩

end ClosureAndKeyLemma

/-! ### 4. Technical Lemma, Excluded Bound, and Main Theorem -/

section TechnicalAndMain

private lemma card_filter_supset {n : ℕ} (F : Finset (Fin n)) :
    (Finset.univ.filter fun X : Finset (Fin n) ↦ F ⊆ X).card = 2 ^ (n - F.card) := by
  rw [← show (Finset.univ \ F).card = n - F.card by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin], ← card_powerset]
  exact card_bij (fun X _ ↦ X \ F)
    (fun _ _ ↦ mem_powerset.mpr (subset_sdiff.mpr ⟨subset_univ _, disjoint_sdiff_self_left⟩))
    (fun _ h₁ _ h₂ h ↦ by
      rw [← union_sdiff_of_subset (mem_filter.mp h₁).2,
        ← union_sdiff_of_subset (mem_filter.mp h₂).2, h])
    (fun S hS ↦ ⟨F ∪ S, mem_filter.mpr ⟨mem_univ _, subset_union_left⟩, by
      rw [union_sdiff_left,
        Finset.sdiff_eq_self_iff_disjoint.mpr (subset_sdiff.mp (mem_powerset.mp hS)).2]⟩)

private lemma card_downClosure_ge_of_sized {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hS : (S : Set (Finset (Fin n))).Sized k) {a : Fin k → ℕ} (ha : StrictMono a)
    (hcard : Nat.macaulayBinomVal k a = S.card) :
    ∑ r ∈ range (k + 1), macaulayCascadeShadowSum a r ≤ (downClosure S).card := by
  have hdisj : (range (k + 1) : Set ℕ).PairwiseDisjoint (fun r ↦ ∂^[r] S) :=
    fun r₁ hr₁ r₂ hr₂ _ ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := hS.shadow_iterate (k := r₁) h1; have := hS.shadow_iterate (k := r₂) h2
      rw [mem_coe, mem_range] at hr₁ hr₂; omega
  have hsub : (range (k + 1)).biUnion (fun r ↦ ∂^[r] S) ⊆ downClosure S := biUnion_subset.mpr
    fun _ _ _ hX ↦ let ⟨A, hA, hXA, _⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hX
      mem_downClosure_iff.mpr ⟨A, hA, hXA⟩
  exact (sum_le_sum fun r hr ↦
    kruskalKatona_iterated hS (Nat.le_of_lt_succ (mem_range.mp hr)) ha hcard).trans
      ((card_biUnion hdisj).symm.trans_le (card_le_card hsub))

private lemma two_pow_le_card_downClosure_of_exists {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hbig : ∃ A ∈ S, k ≤ A.card) : 2 ^ k ≤ (downClosure S).card :=
  let ⟨A, hA, hAk⟩ := hbig
  (Nat.pow_le_pow_right (by omega) hAk).trans ((card_powerset A).symm.trans_le
    (card_le_card fun _ hX ↦ mem_downClosure_iff.mpr ⟨A, hA, mem_powerset.mp hX⟩))

private lemma sum_two_pow_succ (k : ℕ) : ∑ j : Fin k, 2 ^ (j.val + 1) = 2 ^ (k + 1) - 2 := by
  induction k with | zero => simp | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.pow_succ _ (m + 1)]; have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2; omega

/-- **Lemma `\ref{technical}`** (`condsperner.tex:1058-1083`), subset part 2:
if $S'$ has $k$ sets of size at least $k$, then $|\partial^-(S')| \ge 2^{k+1} - 2$. -/
theorem two_pow_succ_sub_two_le_card_downClosure {n k : ℕ} {S' : Finset (Finset (Fin n))}
    (hcard : S'.card = k) (hsize : ∀ A ∈ S', k ≤ A.card) :
    2 ^ (k + 1) - 2 ≤ (downClosure S').card := by
  by_cases hbig : ∃ A ∈ S', k + 1 ≤ A.card
  · exact (Nat.sub_le _ _).trans (two_pow_le_card_downClosure_of_exists hbig)
  · push Not at hbig
    have hS : (S' : Set (Finset (Fin n))).Sized k := fun A hA ↦
      Nat.le_antisymm (Nat.lt_succ_iff.mp (hbig A hA)) (hsize A hA)
    let a : Fin k → ℕ := fun i ↦ i.val + 1
    have ha : StrictMono a := fun _ _ hij ↦ Nat.add_lt_add_right hij 1
    have hval : Nat.macaulayBinomVal k a = S'.card := by
      rw [Nat.macaulayBinomVal_def, hcard]; simp [a]
    have hsum : ∑ r ∈ range (k + 1), macaulayCascadeShadowSum a r = 2 ^ (k + 1) - 2 := by
      simp_rw [macaulayCascadeShadowSum_def]; rw [sum_comm]
      have hinner (j : Fin k) : ∑ r ∈ range (k + 1),
          (if r ≤ j.val + 1 ∧ j.val + 1 ≤ a j then (a j).choose (j.val + 1 - r) else 0) =
          2 ^ (j.val + 1) := by
        rw [← sum_range_add_sum_Ico _ (by omega : j.val + 2 ≤ k + 1), add_comm,
          sum_eq_zero (fun r hr ↦ by
            have := (mem_Ico.mp hr).1; simp [show ¬ r ≤ j.val + 1 by omega]), zero_add]
        have h1 : ∑ r ∈ range (j.val + 2),
            (if r ≤ j.val + 1 ∧ j.val + 1 ≤ a j then (a j).choose (j.val + 1 - r) else 0) =
            ∑ r ∈ range (j.val + 2), (j.val + 1).choose r := sum_congr rfl fun r hr ↦ by
          have := mem_range.mp hr; simp [a, show r ≤ j.val + 1 by omega]
        rw [h1, Nat.sum_range_choose]
      rw [sum_congr rfl fun j _ ↦ hinner j, sum_two_pow_succ]
    exact hsum ▸ card_downClosure_ge_of_sized hS ha hval

/-- **Lemma `\ref{technical}`** (`condsperner.tex:1058-1083`), subset part 1:
if $S$ has $k + 1$ sets of size at least $k$, then $|\partial^-(S)| \ge 2^{k+1} - 1$. -/
theorem two_pow_succ_sub_one_le_card_downClosure {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hcard : S.card = k + 1) (hsize : ∀ A ∈ S, k ≤ A.card) :
    2 ^ (k + 1) - 1 ≤ (downClosure S).card := by
  by_cases hbig : ∃ A ∈ S, k + 1 ≤ A.card
  · exact (Nat.sub_le _ _).trans (two_pow_le_card_downClosure_of_exists hbig)
  · push Not at hbig; obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < S.card)
    have hdn := two_pow_succ_sub_two_le_card_downClosure
      (show (S.erase A₀).card = k by rw [card_erase_of_mem hA₀, hcard]; omega)
      (fun A hA ↦ hsize A (erase_subset _ _ hA))
    have hsub : insert A₀ (downClosure (S.erase A₀)) ⊆ downClosure S := insert_subset_iff.mpr
      ⟨mem_downClosure_iff.mpr ⟨A₀, hA₀, Subset.rfl⟩, fun _ hX ↦
        let ⟨B, hB, hXB⟩ := mem_downClosure_iff.mp hX
        mem_downClosure_iff.mpr ⟨B, erase_subset _ _ hB, hXB⟩⟩
    have hn : A₀ ∉ downClosure (S.erase A₀) := fun hm ↦ by
      obtain ⟨B, hB, hAB⟩ := mem_downClosure_iff.mp hm
      have := hsize B (erase_subset _ _ hB); have := hbig B (erase_subset _ _ hB)
      have := hsize A₀ hA₀; have := hbig A₀ hA₀
      exact (mem_erase.mp hB).1 (eq_of_subset_of_card_le hAB (by omega)).symm
    have hle := card_le_card hsub; rw [card_insert_of_notMem hn] at hle
    have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2; omega

private lemma compl_card_ge_of_mem_compls {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ S, A.card ≤ k) {B : Finset (Fin n)} (hB : B ∈ Sᶜˢ) : n - k ≤ B.card := by
  have := hsize Bᶜ (mem_compls.mp hB); rw [← compl_compl B, card_compl, Fintype.card_fin]
  have := card_le_n Bᶜ; omega

/-- **Lemma `\ref{technical}`** (`condsperner.tex:1058-1083`), superset part 1 (via `compls`):
if $S$ has $n - k + 1$ sets of size at most $k$, then $|\partial^+(S)| \ge 2^{n-k+1} - 1$. -/
theorem two_pow_sub_succ_sub_one_le_card_upClosure {n k : ℕ} {S : Finset (Finset (Fin n))}
    (hcard : S.card = n - k + 1) (hsize : ∀ A ∈ S, A.card ≤ k) :
    2 ^ (n - k + 1) - 1 ≤ (upClosure S).card := by
  have hdn := two_pow_succ_sub_one_le_card_downClosure (by rw [card_compls, hcard])
    (fun _ hB ↦ compl_card_ge_of_mem_compls hsize hB)
  rwa [downClosure_compls S, card_compls] at hdn

/-- **Lemma `\ref{technical}`** (`condsperner.tex:1058-1083`), superset part 2 (via `compls`):
if $S'$ has $n - k$ sets of size at most $k$, then $|\partial^+(S')| \ge 2^{n-k+1} - 2$. -/
theorem two_pow_sub_succ_sub_two_le_card_upClosure {n k : ℕ} {S' : Finset (Finset (Fin n))}
    (hcard : S'.card = n - k) (hsize : ∀ A ∈ S', A.card ≤ k) :
    2 ^ (n - k + 1) - 2 ≤ (upClosure S').card := by
  have hdn := two_pow_succ_sub_two_le_card_downClosure (by rw [card_compls, hcard])
    (fun _ hB ↦ compl_card_ge_of_mem_compls hsize hB)
  rwa [downClosure_compls S', card_compls] at hdn

private lemma pow_two_sub_add_pow_two_ge {n k : ℕ} (hk : k ≤ n) :
    (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) ≤ 2 ^ (n - k) + 2 ^ k := by
  split_ifs with hev
  · rcases hev with ⟨m, rfl⟩; rw [show (m + m) / 2 = m by omega]
    rcases lt_trichotomy k m with h | heq | h
    · exact (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ m + m - k)).trans
        (Nat.le_add_right _ _)
    · rw [heq, show m + m - m = m by omega, Nat.pow_succ]; omega
    · exact (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ k)).trans (Nat.le_add_left _ _)
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev; rw [show (2 * m + 1 - 1) / 2 = m by omega]
    have hpow : 3 * 2 ^ m ≤ 2 ^ (m + 2) := by rw [Nat.pow_add]; norm_num; omega
    rcases le_or_gt k m with h | h
    · rcases eq_or_lt_of_le h with heq | hlt
      · rw [heq, show 2 * m + 1 - m = m + 1 by omega, Nat.pow_succ]; omega
      · exact (hpow.trans (Nat.pow_le_pow_right (by omega)
          (by omega : m + 2 ≤ 2 * m + 1 - k))).trans (Nat.le_add_right _ _)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
      · rw [← heq, show 2 * m + 1 - (m + 1) = m by omega, Nat.pow_succ]; omega
      · exact (hpow.trans (Nat.pow_le_pow_right (by omega) (by omega : m + 2 ≤ k))).trans
          (Nat.le_add_left _ _)

private lemma even_odd_bound_eq (n : ℕ) :
    (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) =
      2 ^ (n - n / 2) + 2 ^ (n / 2) := by
  split_ifs with hev
  · rcases hev with ⟨m, rfl⟩
    rw [show (m + m) / 2 = m by omega, show m + m - m = m by omega, Nat.pow_succ]; omega
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
    rw [show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 - 1) / 2 = m by omega,
      show 2 * m + 1 - m = m + 1 by omega, Nat.pow_succ]; omega

private lemma disconnected_bound_range {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) ∧
      (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) ≤ 2 ^ n := by
  rw [even_odd_bound_eq]
  have := Nat.one_le_pow (n - n / 2) 2 (by omega); have := Nat.one_le_pow (n / 2) 2 (by omega)
  have : 2 ^ (n - n / 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ (n / 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by rw [← mul_two, ← Nat.pow_succ]; congr 1; omega
  omega

private lemma card_closure_mono {n : ℕ} {S T : Finset (Finset (Fin n))} (h : S ⊆ T) :
    (downClosure S).card ≤ (downClosure T).card ∧ (upClosure S).card ≤ (upClosure T).card :=
  ⟨card_le_card fun _ hX ↦ let ⟨A, hA, hXA⟩ := mem_downClosure_iff.mp hX
      mem_downClosure_iff.mpr ⟨A, h hA, hXA⟩,
    card_le_card fun _ hX ↦ let ⟨A, hA, hAX⟩ := mem_upClosure_iff.mp hX
      mem_upClosure_iff.mpr ⟨A, h hA, hAX⟩⟩

/-- **Lemma `\ref{bound excluded}`** (`condsperner.tex:1087-1116`):
$|\partial^+(\mathcal{F}^+)| + |\partial^-(\mathcal{F}^-)|$ is at least $2^{n/2+1} - 2$ ($n$ even)
and $3 \cdot 2^{(n-1)/2} - 2$ ($n$ odd). -/
theorem card_upClosure_fPlus_add_card_downClosure_fMinus_ge {n : ℕ}
    {ℱ 𝒜 ℬ : Finset (Finset (Fin n))} (hopt : IsOptimalDisconnected ℱ) (hsplit : IsSplit ℱ 𝒜 ℬ) :
    (if Even n then 2 ^ (n / 2 + 1) - 2 else 3 * 2 ^ ((n - 1) / 2) - 2) ≤
      (upClosure (fPlus 𝒜 ℬ)).card + (downClosure (fMinus 𝒜 ℬ)).card := by
  have hn2 := two_le_of_isDisconnected (isOptimalDisconnected_iff.mp hopt).1
  obtain ⟨F, hFm, _⟩ := exists_min_image (fPlus 𝒜 ℬ) Finset.card
    (fPlus_nonempty_and_fMinus_nonempty hopt hsplit).1
  set k := F.card; have hk2 := two_le_card_of_mem_fPlus hopt hsplit hFm
  have hkn : k ≤ n := card_le_n F
  have hupF : 2 ^ (n - k) ≤ (upClosure (fPlus 𝒜 ℬ)).card := (card_filter_supset F).symm.trans_le
    (card_le_card fun _ hX ↦ mem_upClosure_iff.mpr ⟨F, hFm, (mem_filter.mp hX).2⟩)
  have htarget : ∀ s, (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) ≤ s →
      (if Even n then 2 ^ (n / 2 + 1) - 2 else 3 * 2 ^ ((n - 1) / 2) - 2) ≤ s - 2 := fun s h ↦ by
    split_ifs at h ⊢ <;> omega
  by_cases hGbig : ∃ G ∈ fMinus 𝒜 ℬ, k ≤ G.card
  · exact ((htarget _ (pow_two_sub_add_pow_two_ge hkn)).trans (Nat.sub_le _ _)).trans
      (Nat.add_le_add hupF (two_pow_le_card_downClosure_of_exists hGbig))
  · push Not at hGbig; let S := (fMinus 𝒜 ℬ).filter fun G ↦ k - 2 ≤ G.card
    have hScard : k - 1 ≤ S.card := card_sub_one_le_card_fMinus_filter_of_mem_fPlus hopt hsplit hFm
    by_cases hGeq : ∃ G ∈ fMinus 𝒜 ℬ, G.card = k - 2
    · obtain ⟨G, hGm, hGcard⟩ := hGeq
      have hkey_up := sub_card_sub_one_le_card_fPlus_filter_of_mem_fMinus hopt hsplit hGm
      rw [hGcard, show n - (k - 2) - 1 = n - k + 1 by omega, show k - 2 + 2 = k by omega] at hkey_up
      obtain ⟨T₀, hT₀sub, hT₀card⟩ := exists_subset_card_eq hkey_up
      have hup_fin : 2 ^ (n - k + 1) - 1 ≤ (upClosure (fPlus 𝒜 ℬ)).card :=
        (two_pow_sub_succ_sub_one_le_card_upClosure hT₀card fun A hA ↦
          (mem_filter.mp (hT₀sub hA)).2).trans
          (card_closure_mono (hT₀sub.trans (filter_subset _ _))).2
      obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (by omega : (k - 2) + 1 ≤ S.card)
      have hdn_fin : 2 ^ (k - 1) - 1 ≤ (downClosure (fMinus 𝒜 ℬ)).card := by
        rw [show k - 1 = k - 2 + 1 by omega]
        exact (two_pow_succ_sub_one_le_card_downClosure hS₀card fun A hA ↦
          (mem_filter.mp (hS₀sub hA)).2).trans
          (card_closure_mono (hS₀sub.trans (filter_subset _ _))).1
      have hpow_ge : (if Even n then 2 ^ (n / 2 + 1) else 3 * 2 ^ ((n - 1) / 2)) ≤
          2 ^ (n - k + 1) + 2 ^ (k - 1) := by
        simpa only [show n - (k - 1) = n - k + 1 by omega] using
          pow_two_sub_add_pow_two_ge (by omega : k - 1 ≤ n)
      have := Nat.one_le_pow (n - k + 1) 2 (by omega); have := Nat.one_le_pow (k - 1) 2 (by omega)
      have := Nat.add_le_add hup_fin hdn_fin; exact (htarget _ hpow_ge).trans (by omega)
    · push Not at hGeq; obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq hScard
      have hdn_fin : 2 ^ k - 2 ≤ (downClosure (fMinus 𝒜 ℬ)).card := by
        rw [show k = (k - 1) + 1 by omega]
        exact (two_pow_succ_sub_two_le_card_downClosure hS₀card fun A hA ↦ by
          have hAm := mem_filter.mp (hS₀sub hA); have := hGeq A hAm.1; omega).trans
            (card_closure_mono (hS₀sub.trans (filter_subset _ _))).1
      have hpow_ge := pow_two_sub_add_pow_two_ge hkn
      have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
      have := Nat.add_le_add hupF hdn_fin; exact (htarget _ hpow_ge).trans (by omega)

/-- **Theorem `\ref{disconnected}`** (`condsperner.tex:177-188`, `1120-1130`), upper bound:
for every disconnected family $\mathcal{F} \subseteq 2^{[n]}$,
$|\mathcal{F}| \le 2^n - 2^{n/2+1} + 2$ if $n$ is even, and
$|\mathcal{F}| \le 2^n - 3 \cdot 2^{(n-1)/2} + 2$ if $n$ is odd. -/
theorem card_le_of_isDisconnected {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsDisconnected ℱ) :
    ℱ.card ≤ if Even n then 2 ^ n - 2 ^ (n / 2 + 1) + 2 else 2 ^ n - 3 * 2 ^ ((n - 1) / 2) + 2 := by
  have hn2 := two_le_of_isDisconnected hℱ
  obtain ⟨ℱ', hsub, hopt⟩ := exists_optimalDisconnected_superset hℱ
  obtain ⟨𝒜, ℬ, hsplit⟩ := exists_isSplit_of_isDisconnected (isOptimalDisconnected_iff.mp hopt).1
  have := card_upClosure_fPlus_add_card_downClosure_fMinus_add_card_le hopt hsplit
  have hge2 := card_upClosure_fPlus_add_card_downClosure_fMinus_ge hopt hsplit
  have := card_le_card hsub; obtain ⟨h2, hpow⟩ := disconnected_bound_range hn2
  split_ifs at hge2 h2 hpow ⊢ <;> omega

/-- **Theorem `\ref{disconnected}`** (`condsperner.tex:177-188`, `1129`), sharpness:
for every $n \ge 2$, there exists a disconnected family attaining the bound. -/
theorem exists_isDisconnected_card_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)), IsDisconnected ℱ ∧
      ℱ.card =
        if Even n then 2 ^ n - 2 ^ (n / 2 + 1) + 2 else 2 ^ n - 3 * 2 ^ ((n - 1) / 2) + 2 := by
  let emb : Fin (n / 2) ↪ Fin n := ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let A₀ : Finset (Fin n) := Finset.univ.map emb; have hA₀_card : A₀.card = n / 2 := by simp [A₀]
  let ℬ : Finset (Finset (Fin n)) := Finset.univ.filter fun B ↦ ¬ B ⊆ A₀ ∧ ¬ A₀ ⊆ B
  let ℱ : Finset (Finset (Fin n)) := {A₀} ∪ ℬ
  have hB₀ : ({⟨n / 2, by omega⟩} : Finset (Fin n)) ∈ ℬ := by
    refine mem_filter.mpr ⟨mem_univ _, fun hsub ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨i, _, hi⟩ := mem_map.mp (hsub (mem_singleton_self _))
      change (⟨i.val, by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ at hi
      exact absurd (Fin.mk.inj hi) (by omega)
    · have h0A : (⟨0, by omega⟩ : Fin n) ∈ A₀ := mem_map.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
      exact absurd (congrArg Fin.val (mem_singleton.mp (hsub h0A))) (by dsimp; omega)
  refine ⟨ℱ, isDisconnected_of_split_parts (singleton_nonempty A₀) ⟨_, hB₀⟩
    (disjoint_singleton_left.mpr fun h ↦ (mem_filter.mp h).2.1 Subset.rfl) (fun A hA B hB ↦ by
      rw [mem_singleton.mp hA]; exact ⟨(mem_filter.mp hB).2.2, (mem_filter.mp hB).2.1⟩), ?_⟩
  let U := Finset.univ.filter fun X : Finset (Fin n) ↦ A₀ ⊆ X; let D := A₀.powerset
  have hUD : U ∩ D = {A₀} := by
    ext X; simp only [U, D, mem_inter, mem_filter, mem_univ, true_and, mem_powerset, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1, fun h ↦ h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
  have hcompl : (Finset.univ : Finset (Finset (Fin n))) \ ((U ∪ D) \ {A₀}) = ℱ := by
    ext X; simp only [ℱ, ℬ, U, D, mem_sdiff, mem_univ, true_and, mem_union, mem_filter,
      mem_powerset, mem_singleton]
    by_cases hX : X = A₀
    · subst hX; simp
    · simp only [hX, not_false_eq_true, and_true, not_or, false_or]; exact and_comm
  have hi := card_inter_add_card_union U D
  rw [hUD, card_singleton, card_filter_supset A₀, hA₀_card, card_powerset, hA₀_card] at hi
  rw [← hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_finset,
    Fintype.card_fin, card_sdiff_of_subset (singleton_subset_iff.mpr
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩))), card_singleton,
    Nat.eq_sub_of_add_eq' hi, Nat.sub_sub]
  obtain ⟨h2, hpow⟩ := disconnected_bound_range hn
  rw [← even_odd_bound_eq n]; split_ifs at h2 hpow ⊢ <;> omega

end TechnicalAndMain

end Papers.arxiv_2411_07985
