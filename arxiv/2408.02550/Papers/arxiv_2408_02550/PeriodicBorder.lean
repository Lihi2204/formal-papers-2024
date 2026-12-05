module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.BinaryCounter

/-!
# Product Layering and Periodic Border Tiling System

Formalization of the product tiling system $\mathcal{D}' = \mathcal{D} \times \mathcal{C}$ and
periodic border gadget $\mathcal{D}''$ (`Section 3`, `Periodic tilings`, `Figures fig:border` and
`fig:example`) of Michał Makowski's paper *On the Complexity of the Conditional Independence
Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- `prodTilingSystem`, `isValidTiling_prodTilingSystem_iff`.
- `borderHorizAux`, `borderVertAux`, `periodicBorderSystem`, `borderCenterTile`.
- `periodicBorderSystem_divides`, `periodicBorderSystem_iff`.
- `padTilingSystem`, `padTilingSystem_valid_iff`, `normalizeBinaryInst`,
  `mem_binaryBoundedTilingLang_iff_normalizeBinaryInst`.

## Source correspondence

- `ci-conexptime.tex`, Section 3 (`Periodic tilings`,
  `Figures fig:border` and `fig:example`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

/-! ### Section 2: Product Layering $\mathcal{D}' = \mathcal{D} \times \mathcal{C}$ -/

/-- Cartesian product layering $\mathcal{D}_1 \times \mathcal{D}_2$ of two tiling systems, whose
valid tilings correspond componentwise to pairs of valid tilings by $\mathcal{D}_1$ and
$\mathcal{D}_2$. -/
@[expose] def prodTilingSystem (D₁ D₂ : TilingSystem) : TilingSystem where
  numTiles := D₁.numTiles * D₂.numTiles
  horiz p q :=
    D₁.horiz (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 &&
    D₂.horiz (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
  vert p q :=
    D₁.vert (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 &&
    D₂.vert (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

/-- Definitional unfolding of `prodTilingSystem`. -/
lemma prodTilingSystem_def (D₁ D₂ : TilingSystem) :
    prodTilingSystem D₁ D₂ =
      { numTiles := D₁.numTiles * D₂.numTiles
        horiz := fun p q ↦
          D₁.horiz (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 &&
          D₂.horiz (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
        vert := fun p q ↦
          D₁.vert (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 &&
          D₂.vert (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 } := by
  unfold prodTilingSystem; rfl

/-- A tiling of `prodTilingSystem D₁ D₂` is valid iff both component projections are valid. -/
theorem isValidTiling_prodTilingSystem_iff (D₁ D₂ : TilingSystem) {k l : ℕ}
    (f : Fin k → Fin l → Fin (prodTilingSystem D₁ D₂).numTiles) :
    IsValidTiling (prodTilingSystem D₁ D₂) f ↔
      IsValidTiling D₁ (fun m n ↦ (finProdFinEquiv.symm (f m n)).1) ∧
      IsValidTiling D₂ (fun m n ↦ (finProdFinEquiv.symm (f m n)).2) := by
  unfold prodTilingSystem at f ⊢
  rw [isValidTiling_def, isValidTiling_def, isValidTiling_def]
  simp only [Bool.and_eq_true, forall_and]
  tauto

/-! ### Section 3: Periodic Border System $\mathcal{D}''$ (`Figures fig:border, fig:example`) -/

section BorderAux

/-- Horizontal adjacency relation on `Fin D'.numTiles ⊕ Fin 5` for `periodicBorderSystem`. -/
@[expose] def borderHorizAux (D' : TilingSystem) :
    Fin D'.numTiles ⊕ Fin 5 → Fin D'.numTiles ⊕ Fin 5 → Bool
  | .inr 0, .inr 3 => true
  | .inr 1, .inr 1 => true
  | .inr 1, .inr 4 => true
  | .inr 2, .inl _ => true
  | .inr 3, .inr 1 => true
  | .inr 4, .inr 0 => true
  | .inl _, .inr 2 => true
  | .inl d₁, .inl d₂ => D'.horiz d₁ d₂
  | _, _ => false

/-- Vertical adjacency relation on `Fin D'.numTiles ⊕ Fin 5` for `periodicBorderSystem`. -/
@[expose] def borderVertAux (D' : TilingSystem) (S F : Fin D'.numTiles → Bool) :
    Fin D'.numTiles ⊕ Fin 5 → Fin D'.numTiles ⊕ Fin 5 → Bool
  | .inr 0, .inr 2 => true
  | .inr 1, .inl _ => true
  | .inr 2, .inr 0 => true
  | .inr 2, .inr 2 => true
  | .inr 3, .inl d => S d
  | .inr 4, .inl _ => true
  | .inl _, .inr 1 => true
  | .inl _, .inr 3 => true
  | .inl d, .inr 4 => F d
  | .inl d₁, .inl d₂ => D'.vert d₁ d₂
  | _, _ => false

/-- Definitional unfolding of `borderHorizAux`. -/
lemma borderHorizAux_def (D' : TilingSystem) (a b : Fin D'.numTiles ⊕ Fin 5) :
    borderHorizAux D' a b =
      match a, b with
      | .inr 0, .inr 3 => true
      | .inr 1, .inr 1 => true
      | .inr 1, .inr 4 => true
      | .inr 2, .inl _ => true
      | .inr 3, .inr 1 => true
      | .inr 4, .inr 0 => true
      | .inl _, .inr 2 => true
      | .inl d₁, .inl d₂ => D'.horiz d₁ d₂
      | _, _ => false := by
  unfold borderHorizAux; rfl

/-- Definitional unfolding of `borderVertAux`. -/
lemma borderVertAux_def (D' : TilingSystem) (S F : Fin D'.numTiles → Bool)
    (a b : Fin D'.numTiles ⊕ Fin 5) :
    borderVertAux D' S F a b =
      match a, b with
      | .inr 0, .inr 2 => true
      | .inr 1, .inl _ => true
      | .inr 2, .inr 0 => true
      | .inr 2, .inr 2 => true
      | .inr 3, .inl d => S d
      | .inr 4, .inl _ => true
      | .inl _, .inr 1 => true
      | .inl _, .inr 3 => true
      | .inl d, .inr 4 => F d
      | .inl d₁, .inl d₂ => D'.vert d₁ d₂
      | _, _ => false := by
  unfold borderVertAux; rfl

end BorderAux

/-- Periodic border tiling system $\mathcal{D}''$ (`Figure fig:border`) obtained by adjoining the
5 border tiles (`0` = $\tileC$, `1` = $\tileH$, `2` = $\tileV$, `3` = $\tileZeroA$,
`4` = $\tileOneA$) to `D'` with starting subset `S` and final subset `F`. -/
@[expose] def periodicBorderSystem (D' : TilingSystem) (S F : Fin D'.numTiles → Bool) :
    TilingSystem where
  numTiles := D'.numTiles + 5
  horiz i j := borderHorizAux D' (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  vert i j := borderVertAux D' S F (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- Definitional unfolding of `periodicBorderSystem`. -/
lemma periodicBorderSystem_def (D' : TilingSystem) (S F : Fin D'.numTiles → Bool) :
    periodicBorderSystem D' S F =
      { numTiles := D'.numTiles + 5
        horiz := fun i j ↦ borderHorizAux D' (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        vert := fun i j ↦
          borderVertAux D' S F (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) } := by
  unfold periodicBorderSystem; rfl

/-- Designated center border tile $\tileC$ (`Sum.inr 0`) of `periodicBorderSystem D' S F`. -/
@[expose] def borderCenterTile {D' : TilingSystem} {S F : Fin D'.numTiles → Bool} :
    Fin (periodicBorderSystem D' S F).numTiles :=
  finSumFinEquiv (Sum.inr 0)

/-- Definitional unfolding of `borderCenterTile`. -/
lemma borderCenterTile_def {D' : TilingSystem} {S F : Fin D'.numTiles → Bool} :
    (borderCenterTile : Fin (periodicBorderSystem D' S F).numTiles) =
      finSumFinEquiv (Sum.inr 0) := by
  unfold borderCenterTile; rfl

/-- Underlying natural-number index of `borderCenterTile`. -/
@[simp] lemma borderCenterTile_val {D' : TilingSystem} {S F : Fin D'.numTiles → Bool} :
    (borderCenterTile (D' := D') (S := S) (F := F)).1 = D'.numTiles := by
  unfold borderCenterTile; simp [finSumFinEquiv]

section BorderProofs

private lemma fin_mk_eq {n i j : ℕ} (h : i = j) (hi : i < n) (hj : j < n) :
    (⟨i, hi⟩ : Fin n) = ⟨j, hj⟩ :=
  Fin.ext h

private def borderBoxTile {D' : TilingSystem} {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → Fin k → Fin D'.numTiles) (x y : Fin (k + 1)) :
    Fin D'.numTiles ⊕ Fin 5 :=
  if hx : x.1 = 0 then
    if y.1 = 0 then .inr 0 else .inr 2
  else if hy : y.1 = 0 then
    if x.1 = 1 then .inr 3
    else if x.1 = k then .inr 4
    else .inr 1
  else
    .inl (f ⟨x.1 - 1, by omega⟩ ⟨y.1 - 1, by omega⟩)

private lemma periodicBorderSystem_exists_of_valid (D' : TilingSystem)
    (S F : Fin D'.numTiles → Bool) {k : ℕ} (hk : 3 ≤ k)
    (f : Fin k → Fin k → Fin D'.numTiles) (hf : IsValidTiling D' f)
    (hS : S (f ⟨0, by omega⟩ ⟨0, by omega⟩) = true)
    (hF : F (f ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩) = true) :
    ∃ g : Fin (k + 1) → Fin (k + 1) → Fin (periodicBorderSystem D' S F).numTiles,
      IsPeriodicTiling (periodicBorderSystem D' S F) g ∧
      g ⟨0, by omega⟩ ⟨0, by omega⟩ = borderCenterTile := by
  have hf' := (isValidTiling_def _ _).mp hf
  let g (x y : Fin (k + 1)) : Fin (periodicBorderSystem D' S F).numTiles :=
    finSumFinEquiv (borderBoxTile hk f x y)
  refine ⟨g, ?_, ?_⟩
  · rw [isPeriodicTiling_def, isValidTiling_def]
    refine ⟨⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩, ⟨fun _ n ↦ ?_, fun m _ ↦ ?_⟩⟩
    · simp only [g, periodicBorderSystem, Equiv.symm_apply_apply, borderBoxTile]
      by_cases hm0 : m = 0
      · subst hm0; by_cases hn0 : n.1 = 0 <;> simp [hn0, borderHorizAux]
      · by_cases hn0 : n.1 = 0
        · simp only [hm0, show m + 1 ≠ 0 by omega, hn0, ↓reduceDIte]
          by_cases hm1 : m = 1
          · subst hm1; simp [show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) ≠ k by omega, borderHorizAux]
          · by_cases hmk : m + 1 = k <;>
              simp [hm0, hm1, show m ≠ k by omega, show k ≠ 1 by omega, hmk, borderHorizAux]
        · simp only [hm0, show m + 1 ≠ 0 by omega, hn0, ↓reduceDIte, borderHorizAux]
          rw [fin_mk_eq (show m + 1 - 1 = m - 1 + 1 by omega) (by omega) (by omega)]
          exact hf'.1 (m - 1) (by omega) ⟨n.1 - 1, by omega⟩
    · simp only [g, periodicBorderSystem, Equiv.symm_apply_apply, borderBoxTile]
      by_cases hm0 : m.1 = 0
      · by_cases hn0 : n = 0 <;> simp [hm0, hn0, borderVertAux]
      · by_cases hn0 : n = 0
        · subst hn0
          simp only [hm0, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
          by_cases hm1 : m.1 = 1
          · simp only [hm1, ↓reduceIte, borderVertAux]; exact hS
          · by_cases hmk : m.1 = k <;> simp [hm1, hmk, show k ≠ 1 by omega, borderVertAux]
        · simp only [hm0, hn0, show n + 1 ≠ 0 by omega, ↓reduceDIte, borderVertAux]
          rw [fin_mk_eq (show n + 1 - 1 = n - 1 + 1 by omega) (by omega) (by omega)]
          exact hf'.2 ⟨m.1 - 1, by omega⟩ (n - 1) (by omega)
    · simp only [g, periodicBorderSystem, Equiv.symm_apply_apply, borderBoxTile, Nat.add_sub_cancel]
      by_cases hn0 : n.1 = 0 <;>
        simp [show k ≠ 0 by omega, show k ≠ 1 by omega, hn0, borderHorizAux]
    · simp only [g, periodicBorderSystem, Equiv.symm_apply_apply, borderBoxTile, Nat.add_sub_cancel]
      by_cases hm0 : m.1 = 0
      · simp [hm0, show k ≠ 0 by omega, borderVertAux]
      · simp only [hm0, show k ≠ 0 by omega, ↓reduceDIte]
        by_cases hm1 : m.1 = 1
        · simp [hm1, borderVertAux]
        · by_cases hmk : m.1 = k
          · simp only [hmk, show k ≠ 1 by omega, ↓reduceIte, borderVertAux]; exact hF
          · simp [hm1, hmk, borderVertAux]
  · simp [g, borderCenterTile, borderBoxTile]; rfl

private lemma periodicTiling_shift {D : TilingSystem} {W H : ℕ}
    (g : Fin W → Fin H → Fin D.numTiles) (hg : IsPeriodicTiling D g)
    (i₀ : Fin W) (j₀ : Fin H) :
    let hW : 0 < W := Fin.pos i₀
    let hH : 0 < H := Fin.pos j₀
    IsPeriodicTiling D (fun (x : Fin W) (y : Fin H) ↦
      g ⟨(i₀.1 + x.1) % W, Nat.mod_lt _ hW⟩ ⟨(j₀.1 + y.1) % H, Nat.mod_lt _ hH⟩) := by
  intro hW hH
  have hg' := (isPeriodicTiling_def _ _).mp hg
  have hgv := (isValidTiling_def _ _).mp hg'.1
  have hStepH : ∀ (a : ℕ) (y : Fin H),
      D.horiz (g ⟨a % W, Nat.mod_lt _ hW⟩ y) (g ⟨(a + 1) % W, Nat.mod_lt _ hW⟩ y) = true := by
    intro a y
    have hlt := Nat.mod_lt a hW
    by_cases hlast : a % W + 1 < W
    · have hmod : (a + 1) % W = a % W + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W), Nat.mod_eq_of_lt hlast]
      rw [fin_mk_eq hmod (Nat.mod_lt _ hW) hlast]; exact hgv.1 (a % W) hlast y
    · have heq1 : a % W = W - 1 := by omega
      have hmod : (a + 1) % W = 0 := by
        rw [Nat.add_mod, heq1]
        by_cases hW1 : W = 1
        · subst hW1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < W), show W - 1 + 1 = W by omega, Nat.mod_self]
      rw [fin_mk_eq heq1 (Nat.mod_lt _ hW) (by omega), fin_mk_eq hmod (Nat.mod_lt _ hW) hW]
      exact hg'.2.1 hW y
  have hStepV : ∀ (x : Fin W) (b : ℕ),
      D.vert (g x ⟨b % H, Nat.mod_lt _ hH⟩) (g x ⟨(b + 1) % H, Nat.mod_lt _ hH⟩) = true := by
    intro x b
    have hlt := Nat.mod_lt b hH
    by_cases hlast : b % H + 1 < H
    · have hmod : (b + 1) % H = b % H + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < H), Nat.mod_eq_of_lt hlast]
      rw [fin_mk_eq hmod (Nat.mod_lt _ hH) hlast]; exact hgv.2 x (b % H) hlast
    · have heq1 : b % H = H - 1 := by omega
      have hmod : (b + 1) % H = 0 := by
        rw [Nat.add_mod, heq1]
        by_cases hH1 : H = 1
        · subst hH1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < H), show H - 1 + 1 = H by omega, Nat.mod_self]
      rw [fin_mk_eq heq1 (Nat.mod_lt _ hH) (by omega), fin_mk_eq hmod (Nat.mod_lt _ hH) hH]
      exact hg'.2.2 x hH
  rw [isPeriodicTiling_def, isValidTiling_def]
  refine ⟨⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩, ⟨fun _ n ↦ ?_, fun m _ ↦ ?_⟩⟩
  · simpa [Nat.add_assoc] using hStepH (i₀.1 + m) ⟨(j₀.1 + n.1) % H, Nat.mod_lt _ hH⟩
  · simpa [Nat.add_assoc] using hStepV ⟨(i₀.1 + m.1) % W, Nat.mod_lt _ hW⟩ (j₀.1 + n)
  · have hwrap : (i₀.1 + (W - 1) + 1) % W = (i₀.1 + 0) % W := by
      rw [show i₀.1 + (W - 1) + 1 = i₀.1 + W by omega, Nat.add_mod_right, Nat.add_zero]
    have h := hStepH (i₀.1 + (W - 1)) ⟨(j₀.1 + n.1) % H, Nat.mod_lt _ hH⟩
    rwa [fin_mk_eq hwrap (Nat.mod_lt _ hW) (Nat.mod_lt _ hW)] at h
  · have hwrap : (j₀.1 + (H - 1) + 1) % H = (j₀.1 + 0) % H := by
      rw [show j₀.1 + (H - 1) + 1 = j₀.1 + H by omega, Nat.add_mod_right, Nat.add_zero]
    have h := hStepV ⟨(i₀.1 + m.1) % W, Nat.mod_lt _ hW⟩ (j₀.1 + (H - 1))
    rwa [fin_mk_eq hwrap (Nat.mod_lt _ hH) (Nat.mod_lt _ hH)] at h

private lemma borderHorizAux_left_border {D' : TilingSystem}
    {a b : Fin D'.numTiles ⊕ Fin 5}
    (hb : b = .inr 0 ∨ b = .inr 1 ∨ b = .inr 3 ∨ b = .inr 4)
    (hab : borderHorizAux D' a b = true) :
    a = .inr 0 ∨ a = .inr 1 ∨ a = .inr 3 ∨ a = .inr 4 := by
  rcases hb with rfl | rfl | rfl | rfl <;> cases a with
  | inl _ => simp [borderHorizAux_def] at hab
  | inr i => fin_cases i <;> simp [borderHorizAux_def] at hab ⊢

private lemma borderHorizAux_right_border {D' : TilingSystem}
    {a b : Fin D'.numTiles ⊕ Fin 5}
    (ha : a = .inr 0 ∨ a = .inr 3 ∨ a = .inr 1 ∨ a = .inr 4)
    (hab : borderHorizAux D' a b = true) :
    b = .inr 0 ∨ b = .inr 3 ∨ b = .inr 1 ∨ b = .inr 4 := by
  rcases ha with rfl | rfl | rfl | rfl <;> cases b with
  | inl _ => simp [borderHorizAux_def] at hab
  | inr i => fin_cases i <;> simp [borderHorizAux_def] at hab ⊢

private lemma borderVertAux_below_02 {D' : TilingSystem} {S F : Fin D'.numTiles → Bool}
    {a b : Fin D'.numTiles ⊕ Fin 5} (hb : b = .inr 0 ∨ b = .inr 2)
    (hab : borderVertAux D' S F a b = true) :
    a = .inr 0 ∨ a = .inr 2 := by
  rcases hb with rfl | rfl <;> cases a with
  | inl _ => simp [borderVertAux_def] at hab
  | inr i => fin_cases i <;> simp [borderVertAux_def] at hab ⊢

private lemma borderVertAux_above_02 {D' : TilingSystem} {S F : Fin D'.numTiles → Bool}
    {a b : Fin D'.numTiles ⊕ Fin 5} (ha : a = .inr 0 ∨ a = .inr 2)
    (hab : borderVertAux D' S F a b = true) :
    b = .inr 0 ∨ b = .inr 2 := by
  rcases ha with rfl | rfl <;> cases b with
  | inl _ => simp [borderVertAux_def] at hab
  | inr i => fin_cases i <;> simp [borderVertAux_def] at hab ⊢

private lemma periodicBorderSystem_core (D' : TilingSystem) (S F : Fin D'.numTiles → Bool)
    {k : ℕ} (hk : 3 ≤ k)
    (hsize : ∀ {W' H' : ℕ} (f' : Fin W' → Fin H' → Fin D'.numTiles),
      IsValidTiling D' f' → ∀ (hW : 0 < W') (hH : 0 < H'),
      S (f' ⟨0, hW⟩ ⟨0, hH⟩) = true →
      F (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩) = true →
      W' = k ∧ H' = k)
    {W H : ℕ} (g : Fin W → Fin H → Fin (periodicBorderSystem D' S F).numTiles)
    (hg : IsPeriodicTiling (periodicBorderSystem D' S F) g)
    (i₀ : Fin W) (j₀ : Fin H) (hc : g i₀ j₀ = borderCenterTile) :
    ((k + 1) ∣ W ∧ (k + 1) ∣ H) ∧
    (∃ (hk0 : 0 < k) (f : Fin k → Fin k → Fin D'.numTiles),
      IsValidTiling D' f ∧
      S (f ⟨0, hk0⟩ ⟨0, hk0⟩) = true ∧
      F (f ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩ ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩) = true) := by
  have hW : 0 < W := Fin.pos i₀
  have hH : 0 < H := Fin.pos j₀
  let g₀ (x : Fin W) (y : Fin H) :=
    g ⟨(i₀.1 + x.1) % W, Nat.mod_lt _ hW⟩ ⟨(j₀.1 + y.1) % H, Nat.mod_lt _ hH⟩
  have hg₀ : IsPeriodicTiling (periodicBorderSystem D' S F) g₀ := periodicTiling_shift g hg i₀ j₀
  let c (x y : ℕ) : Fin D'.numTiles ⊕ Fin 5 :=
    finSumFinEquiv.symm (g₀ ⟨x % W, Nat.mod_lt _ hW⟩ ⟨y % H, Nat.mod_lt _ hH⟩)
  have hc00 : c 0 0 = .inr 0 := by
    dsimp only [c, g₀]
    rw [fin_mk_eq (by simp [Nat.mod_eq_of_lt i₀.2]) (Nat.mod_lt _ hW) i₀.2,
      fin_mk_eq (by simp [Nat.mod_eq_of_lt j₀.2]) (Nat.mod_lt _ hH) j₀.2, hc, borderCenterTile,
      Equiv.symm_apply_apply]
  have hcH : ∀ x y, borderHorizAux D' (c x y) (c (x + 1) y) = true := by
    intro x y
    have hg₀' := (isPeriodicTiling_def _ _).mp hg₀
    have hg₀v := (isValidTiling_def _ _).mp hg₀'.1
    have hlt := Nat.mod_lt x hW
    by_cases hlast : x % W + 1 < W
    · have hmod : (x + 1) % W = x % W + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < W), Nat.mod_eq_of_lt hlast]
      dsimp only [c]; rw [fin_mk_eq hmod (Nat.mod_lt _ hW) hlast]
      exact hg₀v.1 (x % W) hlast ⟨y % H, Nat.mod_lt _ hH⟩
    · have heq1 : x % W = W - 1 := by omega
      have hmod : (x + 1) % W = 0 := by
        rw [Nat.add_mod, heq1]
        by_cases hW1 : W = 1
        · subst hW1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < W), show W - 1 + 1 = W by omega, Nat.mod_self]
      dsimp only [c]; rw [fin_mk_eq heq1 (Nat.mod_lt _ hW) (by omega),
        fin_mk_eq hmod (Nat.mod_lt _ hW) hW]
      exact hg₀'.2.1 hW ⟨y % H, Nat.mod_lt _ hH⟩
  have hcV : ∀ x y, borderVertAux D' S F (c x y) (c x (y + 1)) = true := by
    intro x y
    have hg₀' := (isPeriodicTiling_def _ _).mp hg₀
    have hg₀v := (isValidTiling_def _ _).mp hg₀'.1
    have hlt := Nat.mod_lt y hH
    by_cases hlast : y % H + 1 < H
    · have hmod : (y + 1) % H = y % H + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < H), Nat.mod_eq_of_lt hlast]
      dsimp only [c]; rw [fin_mk_eq hmod (Nat.mod_lt _ hH) hlast]
      exact hg₀v.2 ⟨x % W, Nat.mod_lt _ hW⟩ (y % H) hlast
    · have heq1 : y % H = H - 1 := by omega
      have hmod : (y + 1) % H = 0 := by
        rw [Nat.add_mod, heq1]
        by_cases hH1 : H = 1
        · subst hH1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < H), show H - 1 + 1 = H by omega, Nat.mod_self]
      dsimp only [c]; rw [fin_mk_eq heq1 (Nat.mod_lt _ hH) (by omega),
        fin_mk_eq hmod (Nat.mod_lt _ hH) hH]
      exact hg₀'.2.2 ⟨x % W, Nat.mod_lt _ hW⟩ hH
  have hRowNextAt : ∀ x y, c x y = .inr 0 →
      ∃ d ≥ 1, c (x + (d + 1)) y = .inr 0 ∧
        (∀ r, 0 < r → r ≤ d → c (x + r) y ≠ .inr 0) ∧
        c (x + 1) y = .inr 3 ∧
        (∀ r, 1 < r → r < d → c (x + r) y = .inr 1) ∧
        c (x + d) y = .inr 4 := by
    intro x y hxy0
    have h1 := hcH x y; rw [hxy0] at h1
    have hc1 : c (x + 1) y = .inr 3 := by
      cases h : c (x + 1) y with
      | inl _ => simp [h, borderHorizAux_def] at h1
      | inr i => fin_cases i <;> simp [h, borderHorizAux_def] at h1 ⊢
    have hW_gt1 : 1 < W := by
      by_contra hle
      have hW1 : W = 1 := by omega
      have hwrap : c (x + 1) y = c x y := by
        dsimp only [c]; rw [show x + 1 = x + W by omega,
          fin_mk_eq (Nat.add_mod_right x W) (Nat.mod_lt _ hW) (Nat.mod_lt _ hW)]
      rw [hwrap, hxy0] at hc1; cases hc1
    have hChain : ∀ rem ≤ W, ∀ s ≥ 1, rem + s = W →
        (∀ r, 1 < r → r ≤ s → c (x + r) y = .inr 1) →
        ∃ d ≥ s, d ≤ W ∧ c (x + (d + 1)) y = .inr 0 ∧
          (∀ r, 1 < r → r < d → c (x + r) y = .inr 1) ∧
          c (x + d) y = .inr 4 := by
      intro rem; induction rem with
      | zero =>
        intro _ s hs1 hsum hall
        have hW1 := hall W hW_gt1 (by omega)
        have hmod : c (x + W) y = c x y := by
          dsimp only [c]; rw [fin_mk_eq (Nat.add_mod_right x W) (Nat.mod_lt _ hW) (Nat.mod_lt _ hW)]
        rw [hmod, hxy0] at hW1; cases hW1
      | succ rem ih =>
        intro hrem s hs1 hsum hall
        have hprev : c (x + s) y = if s = 1 then .inr 3 else .inr 1 := by
          by_cases hs1' : s = 1
          · simp [hs1', hc1]
          · simp [hs1', hall s (by omega) le_rfl]
        have hh := hcH (x + s) y
        rw [show x + s + 1 = x + (s + 1) by omega, hprev] at hh
        by_cases hs1' : s = 1
        · simp only [hs1', ↓reduceIte] at hh
          have hs2 : c (x + 2) y = .inr 1 := by
            cases h : c (x + 2) y with
            | inl _ => simp [h, borderHorizAux_def] at hh
            | inr i => fin_cases i <;> simp [h, borderHorizAux_def] at hh ⊢
          have hgoal := ih (by omega) 2 (by omega) (by omega) fun r hr1 hr2 ↦ by
            obtain rfl : r = 2 := by omega
            exact hs2
          rcases hgoal with ⟨d, hd2, hdW, hc0, hmid, hend⟩
          exact ⟨d, by omega, hdW, hc0, hmid, hend⟩
        · simp only [hs1', ↓reduceIte] at hh
          cases hnxt : c (x + (s + 1)) y with
          | inl _ => simp [hnxt, borderHorizAux_def] at hh
          | inr i =>
            fin_cases i
            · simp [hnxt, borderHorizAux_def] at hh
            · have hgoal := ih (by omega) (s + 1) (by omega) (by omega) fun r hr1 hr2 ↦ by
                rcases Nat.lt_or_eq_of_le hr2 with hlt | rfl
                · exact hall r hr1 (by omega)
                · exact hnxt
              rcases hgoal with ⟨d, hds, hdW, hc0, hmid, hend⟩
              exact ⟨d, by omega, hdW, hc0, hmid, hend⟩
            · simp [hnxt, borderHorizAux_def] at hh
            · simp [hnxt, borderHorizAux_def] at hh
            · have hh2 := hcH (x + (s + 1)) y
              rw [show x + (s + 1) + 1 = x + (s + 1 + 1) by omega, hnxt] at hh2
              have hcenter : c (x + (s + 1 + 1)) y = .inr 0 := by
                cases h : c (x + (s + 1 + 1)) y with
                | inl _ => simp [h, borderHorizAux_def] at hh2
                | inr j => fin_cases j <;> simp [h, borderHorizAux_def] at hh2 ⊢
              exact ⟨s + 1, by omega, by omega, hcenter,
                fun r hr1 hr2 ↦ hall r hr1 (by omega), hnxt⟩
    obtain ⟨d, hd1, _, hcenter, hmid, hend⟩ :=
      hChain (W - 1) (by omega) 1 le_rfl (by omega) (fun _ h1 h2 ↦ by omega)
    refine ⟨d, hd1, hcenter, fun r hr1 hrd ↦ ?_, hc1, hmid, hend⟩
    by_cases hr1' : r = 1
    · rw [hr1', hc1]; intro h; cases h
    · by_cases hrd' : r = d
      · rw [hrd', hend]; intro h; cases h
      · rw [hmid r (by omega) (by omega)]; intro h; cases h
  have hColNext : ∀ x y, c x y = .inr 0 →
      ∃ e ≥ 1, c x (y + (e + 1)) = .inr 0 ∧
        (∀ s, 0 < s → s ≤ e → c x (y + s) = .inr 2) := by
    intro x y hy0
    have h1 := hcV x y; rw [hy0] at h1
    have hc1 : c x (y + 1) = .inr 2 := by
      cases h : c x (y + 1) with
      | inl _ => simp [h, borderVertAux_def] at h1
      | inr i => fin_cases i <;> simp [h, borderVertAux_def] at h1 ⊢
    have hH_gt1 : 1 < H := by
      by_contra hle
      have hH1 : H = 1 := by omega
      have hwrap : c x (y + 1) = c x y := by
        dsimp only [c]; rw [show y + 1 = y + H by omega,
          fin_mk_eq (Nat.add_mod_right y H) (Nat.mod_lt _ hH) (Nat.mod_lt _ hH)]
      rw [hwrap, hy0] at hc1; cases hc1
    have hChain : ∀ rem ≤ H, ∀ s ≥ 1, rem + s = H →
        (∀ r, 0 < r → r ≤ s → c x (y + r) = .inr 2) →
        ∃ e ≥ s, c x (y + (e + 1)) = .inr 0 ∧
          (∀ r, 0 < r → r ≤ e → c x (y + r) = .inr 2) := by
      intro rem; induction rem with
      | zero =>
        intro _ s hs1 hsum hall
        have hH1 := hall H (by omega) (by omega)
        have hmod : c x (y + H) = c x y := by
          dsimp only [c]; rw [fin_mk_eq (Nat.add_mod_right y H) (Nat.mod_lt _ hH) (Nat.mod_lt _ hH)]
        rw [hmod, hy0] at hH1; cases hH1
      | succ rem ih =>
        intro hrem s hs1 hsum hall
        have hv := hcV x (y + s)
        rw [show y + s + 1 = y + (s + 1) by omega, hall s (by omega) le_rfl] at hv
        cases hnxt : c x (y + (s + 1)) with
        | inl _ => simp [hnxt, borderVertAux_def] at hv
        | inr i =>
          fin_cases i
          · exact ⟨s, le_rfl, hnxt, hall⟩
          · simp [hnxt, borderVertAux_def] at hv
          · have hgoal := ih (by omega) (s + 1) (by omega) (by omega) fun r hr1 hr2 ↦ by
              rcases Nat.lt_or_eq_of_le hr2 with hlt | rfl
              · exact hall r hr1 (by omega)
              · exact hnxt
            rcases hgoal with ⟨e, hes, hc0, hcol⟩
            exact ⟨e, by omega, hc0, hcol⟩
          · simp [hnxt, borderVertAux_def] at hv
          · simp [hnxt, borderVertAux_def] at hv
    exact hChain (H - 1) (by omega) 1 le_rfl (by omega) fun r hr1 hr2 ↦ by
      obtain rfl : r = 1 := by omega
      exact hc1
  have hColUp02 : ∀ x' y', c x' y' = .inr 0 →
      ∀ q, c x' (y' + q) = .inr 0 ∨ c x' (y' + q) = .inr 2 := by
    intro x' y' hxy' q; induction q with
    | zero => exact Or.inl (by simpa using hxy')
    | succ q ihq =>
      have hv := hcV x' (y' + q); rw [show y' + (q + 1) = y' + q + 1 by omega]
      exact borderVertAux_above_02 ihq hv
  have hRowInBorder : ∀ x y, c 0 y = .inr 0 →
      c x y = .inr 0 ∨ c x y = .inr 3 ∨ c x y = .inr 1 ∨ c x y = .inr 4 := by
    intro x y hy0; induction x with
    | zero => exact Or.inl hy0
    | succ x ihx => exact borderHorizAux_right_border ihx (hcH x y)
  have hLeftBorder : ∀ a y', c a y' = .inr 0 → ∀ q ≤ a,
      c (a - q) y' = .inr 0 ∨ c (a - q) y' = .inr 1 ∨
        c (a - q) y' = .inr 3 ∨ c (a - q) y' = .inr 4 := by
    intro a y' ha0 q; induction q with
    | zero => intro _; exact Or.inl (by simpa using ha0)
    | succ q ihq =>
      intro hq
      have hh := hcH (a - (q + 1)) y'
      rw [show a - (q + 1) + 1 = a - q by omega] at hh
      exact borderHorizAux_left_border (ihq (by omega)) hh
  have hCenterGrid : ∀ x y, c x 0 = .inr 0 → c 0 y = .inr 0 → c x y = .inr 0 := by
    intro x y hx0 hy0
    rcases by simpa using hColUp02 x 0 hx0 y with h0 | h2
    · exact h0
    · rcases hRowInBorder x y hy0 with h0 | h3 | h1 | h4 <;> rw [h2] at * <;> cases ‹_›
  have hBoxSize : ∀ x y, c x 0 = .inr 0 → c 0 y = .inr 0 →
      (c (x + (k + 1)) 0 = .inr 0 ∧ ∀ r, 0 < r → r ≤ k → c (x + r) 0 ≠ .inr 0) ∧
      (c 0 (y + (k + 1)) = .inr 0 ∧ ∀ s, 0 < s → s ≤ k → c 0 (y + s) ≠ .inr 0) ∧
      (∃ (hk0 : 0 < k) (f : Fin k → Fin k → Fin D'.numTiles),
        IsValidTiling D' f ∧ S (f ⟨0, hk0⟩ ⟨0, hk0⟩) = true ∧
        F (f ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩ ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩) = true) := by
    intro x y hx0 hy0
    have hxy0 : c x y = .inr 0 := hCenterGrid x y hx0 hy0
    obtain ⟨d, hd1, hxc, hxn, hx_one, hx_mid, hx_end⟩ := hRowNextAt x y hxy0
    obtain ⟨e, he1, hyc, hy_col⟩ := hColNext 0 y hy0
    have hxy_top : c x (y + (e + 1)) = .inr 0 := hCenterGrid x (y + (e + 1)) hx0 hyc
    obtain ⟨e_x, _, hxy_top_x, hx_col'⟩ := hColNext x y hxy0
    have hee : e_x = e := by
      by_cases hlt : e_x < e
      · have h0 := hy_col (e_x + 1) (by omega) (by omega)
        have hlb := hLeftBorder x (y + (e_x + 1)) hxy_top_x x le_rfl
        rw [Nat.sub_self, h0] at hlb; rcases hlb with h | h | h | h <;> cases h
      · by_cases hgt : e < e_x
        · have h2 := hx_col' (e + 1) (by omega) (by omega)
          rw [hxy_top] at h2; cases h2
        · omega
    have hx_col : ∀ s, 0 < s → s ≤ e → c x (y + s) = .inr 2 := by
      intro s hs1 hse; rw [← hee] at hse; exact hx_col' s hs1 hse
    obtain ⟨d', hd'1, hxc_top, hxn_top, _, _, hx_end_top⟩ := hRowNextAt x (y + (e + 1)) hxy_top
    have hRow1 : ∀ r, 1 ≤ r → r ≤ d → ∃ tile : Fin D'.numTiles,
        c (x + r) (y + 1) = .inl tile ∧ (r = 1 → S tile = true) := by
      intro r hr1 hrd
      have hv := hcV (x + r) y
      by_cases hr1' : r = 1
      · subst hr1'; rw [hx_one] at hv
        cases htop : c (x + 1) (y + 1) with
        | inr _ => rw [htop] at hv; simp [borderVertAux_def] at hv
        | inl tile =>
          rw [htop] at hv; simp only [borderVertAux_def] at hv
          exact ⟨tile, rfl, fun _ ↦ hv⟩
      · by_cases hrd' : r = d
        · rw [hrd', hx_end] at hv
          cases htop : c (x + r) (y + 1) with
          | inr _ =>
            rw [hrd'] at htop; rw [htop] at hv; simp [borderVertAux_def] at hv
          | inl tile => exact ⟨tile, rfl, fun h ↦ absurd h hr1'⟩
        · rw [hx_mid r (by omega) (by omega)] at hv
          cases htop : c (x + r) (y + 1) with
          | inr _ => rw [htop] at hv; simp [borderVertAux_def] at hv
          | inl tile => exact ⟨tile, rfl, fun h ↦ absurd h hr1'⟩
    have hInterior : ∀ s, 1 ≤ s → s ≤ e → ∀ r, 1 ≤ r → r ≤ d →
        ∃ tile : Fin D'.numTiles, c (x + r) (y + s) = .inl tile := by
      intro s hs1 hse; induction s with
      | zero => omega
      | succ s ihs =>
        intro r hr1 hrd
        by_cases hs0 : s = 0
        · subst hs0; exact ⟨(hRow1 r hr1 hrd).choose, (hRow1 r hr1 hrd).choose_spec.1⟩
        · induction r with
          | zero => omega
          | succ r ihr =>
            by_cases hr0 : r = 0
            · subst hr0
              have hh := hcH x (y + (s + 1))
              rw [hx_col (s + 1) (by omega) hse] at hh
              cases hrt : c (x + 1) (y + (s + 1)) with
              | inr _ => rw [hrt] at hh; simp [borderHorizAux_def] at hh
              | inl tile => exact ⟨tile, rfl⟩
            · obtain ⟨tL, htL⟩ := ihr (by omega) (by omega)
              have hh := hcH (x + r) (y + (s + 1))
              rw [show x + r + 1 = x + (r + 1) by omega, htL] at hh
              cases hrt : c (x + (r + 1)) (y + (s + 1)) with
              | inl tile => exact ⟨tile, rfl⟩
              | inr i =>
                have hi2 : i = 2 := by
                  rw [hrt] at hh; fin_cases i <;> simp [borderHorizAux_def] at hh ⊢
                subst hi2
                have hv_down : ∀ q ≤ s + 1, c (x + (r + 1)) (y + (s + 1 - q)) = .inr 0 ∨
                    c (x + (r + 1)) (y + (s + 1 - q)) = .inr 2 := by
                  intro q; induction q with
                  | zero => intro _; exact Or.inr (by simpa using hrt)
                  | succ q ihq =>
                    intro hq
                    have hv := hcV (x + (r + 1)) (y + (s + 1 - (q + 1)))
                    rw [show y + (s + 1 - (q + 1)) + 1 = y + (s + 1 - q) by omega] at hv
                    exact borderVertAux_below_02 (ihq (by omega)) hv
                have hbot0 := hv_down (s + 1) le_rfl
                simp only [Nat.sub_self, Nat.add_zero] at hbot0
                rcases hbot0 with h0 | h2
                · exact absurd h0 (hxn (r + 1) (by omega) hrd)
                · by_cases hr1' : r + 1 = 1
                  · rw [hr1', hx_one] at h2; cases h2
                  · by_cases hrd' : r + 1 = d
                    · rw [hrd', hx_end] at h2; cases h2
                    · rw [hx_mid (r + 1) (by omega) (by omega)] at h2; cases h2
    have hcenter_top : c (x + (d + 1)) (y + (e + 1)) = .inr 0 := by
      rcases hColUp02 (x + (d + 1)) y hxc (e + 1) with h0 | h2
      · exact h0
      · rcases hRowInBorder (x + (d + 1)) (y + (e + 1)) hyc with h0 | h3 | h1 | h4 <;>
          rw [h2] at * <;> cases ‹_›
    have hdd' : d' = d := by
      by_cases hlt : d' < d
      · obtain ⟨tile, htile⟩ := hInterior e he1 le_rfl (d' + 1) (by omega) (by omega)
        have hv := hcV (x + (d' + 1)) (y + e)
        rw [show y + e + 1 = y + (e + 1) by omega, htile, hxc_top] at hv
        simp [borderVertAux_def] at hv
      · by_cases hgt : d < d'
        · exact absurd hcenter_top (hxn_top (d + 1) (by omega) (by omega))
        · omega
    let f' (r : Fin d) (s : Fin e) : Fin D'.numTiles :=
      Classical.choose (hInterior (s.1 + 1) (by omega) (by omega) (r.1 + 1) (by omega) (by omega))
    have hf'_eq : ∀ (r : Fin d) (s : Fin e),
        c (x + (r.1 + 1)) (y + (s.1 + 1)) = .inl (f' r s) := fun r s ↦
      Classical.choose_spec (hInterior (s.1 + 1) (by omega) (by omega)
        (r.1 + 1) (by omega) (by omega))
    have hf'_valid : IsValidTiling D' f' := by
      rw [isValidTiling_def]
      refine ⟨fun r hr s ↦ ?_, fun r s hs ↦ ?_⟩
      · have hh := hcH (x + (r + 1)) (y + (s.1 + 1))
        rw [show x + (r + 1) + 1 = x + (r + 1 + 1) by omega,
          hf'_eq ⟨r, by omega⟩ s, hf'_eq ⟨r + 1, hr⟩ s] at hh
        exact hh
      · have hv := hcV (x + (r.1 + 1)) (y + (s + 1))
        rw [show y + (s + 1) + 1 = y + (s + 1 + 1) by omega,
          hf'_eq r ⟨s, by omega⟩, hf'_eq r ⟨s + 1, hs⟩] at hv
        exact hv
    have hf'_S : S (f' ⟨0, by omega⟩ ⟨0, by omega⟩) = true := by
      obtain ⟨tile, ht, hSt⟩ := hRow1 1 le_rfl hd1
      have h00 := hf'_eq ⟨0, by omega⟩ ⟨0, by omega⟩
      simp only [Nat.zero_add] at h00
      rw [ht, Sum.inl.injEq] at h00; rw [← h00]; exact hSt rfl
    have hf'_F : F (f' ⟨d - 1, Nat.sub_lt hd1 Nat.one_pos⟩
        ⟨e - 1, Nat.sub_lt he1 Nat.one_pos⟩) = true := by
      have hv := hcV (x + d) (y + e)
      rw [show y + e + 1 = y + (e + 1) by omega,
        show x + d = x + ((d - 1) + 1) by omega,
        show e = (e - 1) + 1 by omega,
        hf'_eq ⟨d - 1, by omega⟩ ⟨e - 1, by omega⟩] at hv
      have hend' : c (x + (d - 1 + 1)) (y + (e - 1 + 1 + 1)) = .inr 4 := by
        rw [show x + (d - 1 + 1) = x + d' by omega, show e - 1 + 1 + 1 = e + 1 by omega]
        exact hx_end_top
      rw [hend'] at hv; exact hv
    obtain ⟨hdk, hek⟩ := hsize f' hf'_valid hd1 he1 hf'_S hf'_F
    let f'' : Fin k → Fin k → Fin D'.numTiles := fun r s ↦
      f' ⟨r.1, by omega⟩ ⟨s.1, by omega⟩
    have hf''_valid : IsValidTiling D' f'' := by
      rw [isValidTiling_def] at hf'_valid ⊢
      refine ⟨fun r hr s ↦ ?_, fun r s hs ↦ ?_⟩
      · exact hf'_valid.1 r (by omega) ⟨s.1, by omega⟩
      · exact hf'_valid.2 ⟨r.1, by omega⟩ s (by omega)
    have hf''_S : S (f'' ⟨0, by omega⟩ ⟨0, by omega⟩) = true := by
      simpa [f''] using hf'_S
    have hf''_F : F (f'' ⟨k - 1, Nat.sub_lt (by omega : 0 < k) Nat.one_pos⟩
        ⟨k - 1, Nat.sub_lt (by omega : 0 < k) Nat.one_pos⟩) = true := by
      dsimp only [f'']
      rwa [fin_mk_eq (show k - 1 = d - 1 by omega) (by omega) (Nat.sub_lt hd1 Nat.one_pos),
        fin_mk_eq (show k - 1 = e - 1 by omega) (by omega) (Nat.sub_lt he1 Nat.one_pos)]
    have hColDown0 : ∀ x' y', c x' y' = .inr 0 → c x' 0 = .inr 0 := by
      intro x' y' hx'y'
      have hdown : ∀ q ≤ y', c x' (y' - q) = .inr 0 ∨ c x' (y' - q) = .inr 2 := by
        intro q; induction q with
        | zero => intro _; exact Or.inl (by simpa using hx'y')
        | succ q ihq =>
          intro hq
          have hv := hcV x' (y' - (q + 1))
          rw [show y' - (q + 1) + 1 = y' - q by omega] at hv
          exact borderVertAux_below_02 (ihq (by omega)) hv
      rcases by simpa using hdown y' le_rfl with h0 | h2
      · exact h0
      · rcases hRowInBorder x' 0 hc00 with h0 | h3 | h1 | h4 <;> rw [h2] at * <;> cases ‹_›
    obtain ⟨d₀, _, hxc0, hxn0, _, _, _⟩ := hRowNextAt x 0 hx0
    have hxc0_y : c (x + (d₀ + 1)) y = .inr 0 := hCenterGrid (x + (d₀ + 1)) y hxc0 hy0
    have hxc_0 : c (x + (k + 1)) 0 = .inr 0 := by
      rw [hdk] at hxc; exact hColDown0 (x + (k + 1)) y hxc
    have hd₀k : d₀ = k := by
      by_cases hlt : d₀ < k
      · exact absurd hxc0_y (hxn (d₀ + 1) (by omega) (by omega))
      · by_cases hgt : k < d₀
        · exact absurd hxc_0 (hxn0 (k + 1) (by omega) (by omega))
        · omega
    rcases hd₀k with rfl
    exact ⟨⟨hxc0, fun r hr1 hrk ↦ hxn0 r hr1 hrk⟩,
      ⟨by rw [← hek]; exact hyc,
        fun s hs1 hsk ↦ by rw [hy_col s hs1 (by omega)]; intro h; cases h⟩,
      ⟨by omega, f'', hf''_valid, hf''_S, hf''_F⟩⟩
  have hRowBlocks : ∀ m, c (m * (k + 1)) 0 = .inr 0 ∧
      ∀ r, 0 < r → r ≤ k → c (m * (k + 1) + r) 0 ≠ .inr 0 := by
    intro m; induction m with
    | zero =>
      have h0 := (hBoxSize 0 0 hc00 hc00).1
      exact ⟨by simpa using hc00, fun r hr1 hrk ↦ by simpa using h0.2 r hr1 hrk⟩
    | succ m ihm =>
      have hnext := (hBoxSize (m * (k + 1)) 0 ihm.1 hc00).1.1
      rw [Nat.succ_mul]
      exact ⟨hnext, (hBoxSize (m * (k + 1) + (k + 1)) 0 hnext hc00).1.2⟩
  have hColBlocks : ∀ m, c 0 (m * (k + 1)) = .inr 0 ∧
      ∀ s, 0 < s → s ≤ k → c 0 (m * (k + 1) + s) ≠ .inr 0 := by
    intro m; induction m with
    | zero =>
      have h0 := (hBoxSize 0 0 hc00 hc00).2.1
      exact ⟨by simpa using hc00, fun s hs1 hsk ↦ by simpa using h0.2 s hs1 hsk⟩
    | succ m ihm =>
      have hnext := (hBoxSize 0 (m * (k + 1)) hc00 ihm.1).2.1.1
      rw [Nat.succ_mul]
      exact ⟨hnext, (hBoxSize 0 (m * (k + 1) + (k + 1)) hc00 hnext).2.1.2⟩
  refine ⟨⟨Nat.dvd_of_mod_eq_zero ?_, Nat.dvd_of_mod_eq_zero ?_⟩, (hBoxSize 0 0 hc00 hc00).2.2⟩
  · by_contra hmod
    have hW0 : c W 0 = .inr 0 := by
      dsimp only [c]; rw [fin_mk_eq (Nat.mod_self W) (Nat.mod_lt _ hW) hW]; exact hc00
    have hdecomp : W = (W / (k + 1)) * (k + 1) + W % (k + 1) := (Nat.div_add_mod' W (k + 1)).symm
    have hlt := Nat.mod_lt W (by omega : 0 < k + 1)
    have hne := (hRowBlocks (W / (k + 1))).2 (W % (k + 1)) (by omega) (by omega)
    rw [← hdecomp] at hne; exact hne hW0
  · by_contra hmod
    have h0H : c 0 H = .inr 0 := by
      dsimp only [c]; rw [fin_mk_eq (Nat.mod_self H) (Nat.mod_lt _ hH) hH]; exact hc00
    have hdecomp : H = (H / (k + 1)) * (k + 1) + H % (k + 1) := (Nat.div_add_mod' H (k + 1)).symm
    have hlt := Nat.mod_lt H (by omega : 0 < k + 1)
    have hne := (hColBlocks (H / (k + 1))).2 (H % (k + 1)) (by omega) (by omega)
    rw [← hdecomp] at hne; exact hne h0H

/-- Any periodic tiling by `periodicBorderSystem D' S F` containing `borderCenterTile` has both
width and height divisible by `k + 1` whenever valid corner-constrained tilings of `D'` have
exact size `k × k`. -/
theorem periodicBorderSystem_divides (D' : TilingSystem) (S F : Fin D'.numTiles → Bool)
    {k : ℕ} (hk : 3 ≤ k)
    (hsize : ∀ {W' H' : ℕ} (f' : Fin W' → Fin H' → Fin D'.numTiles),
      IsValidTiling D' f' → ∀ (hW : 0 < W') (hH : 0 < H'),
      S (f' ⟨0, hW⟩ ⟨0, hH⟩) = true →
      F (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩) = true →
      W' = k ∧ H' = k)
    {W H : ℕ} (g : Fin W → Fin H → Fin (periodicBorderSystem D' S F).numTiles)
    (hg : IsPeriodicTiling (periodicBorderSystem D' S F) g)
    (i₀ : Fin W) (j₀ : Fin H) (hc : g i₀ j₀ = borderCenterTile) :
    (k + 1) ∣ W ∧ (k + 1) ∣ H :=
  (periodicBorderSystem_core D' S F hk hsize g hg i₀ j₀ hc).1

/-- Characterization of periodic tilings of `periodicBorderSystem D' S F` (`Figure fig:border`):
when corner-constrained valid tilings of `D'` have exact dimension `k × k` (`3 ≤ k`),
`periodicBorderSystem D' S F` admits a periodic tiling of size at most `(k + 1) × (k + 1)`
containing `borderCenterTile` iff `D'` admits a valid `k × k` tiling satisfying `S` at `(0, 0)` and
`F` at `(k - 1, k - 1)`. -/
theorem periodicBorderSystem_iff (D' : TilingSystem) (S F : Fin D'.numTiles → Bool)
    {k : ℕ} (hk : 3 ≤ k)
    (hsize : ∀ {W' H' : ℕ} (f' : Fin W' → Fin H' → Fin D'.numTiles),
      IsValidTiling D' f' → ∀ (hW : 0 < W') (hH : 0 < H'),
      S (f' ⟨0, hW⟩ ⟨0, hH⟩) = true →
      F (f' ⟨W' - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H' - 1, Nat.sub_lt hH Nat.one_pos⟩) = true →
      W' = k ∧ H' = k) :
    (∃ (W H : ℕ), 0 < W ∧ W ≤ k + 1 ∧ 0 < H ∧ H ≤ k + 1 ∧
      ∃ (g : Fin W → Fin H → Fin (periodicBorderSystem D' S F).numTiles),
        IsPeriodicTiling (periodicBorderSystem D' S F) g ∧
        ∃ (i : Fin W) (j : Fin H), g i j = borderCenterTile) ↔
    (∃ (hk0 : 0 < k) (f : Fin k → Fin k → Fin D'.numTiles),
      IsValidTiling D' f ∧
      S (f ⟨0, hk0⟩ ⟨0, hk0⟩) = true ∧
      F (f ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩ ⟨k - 1, Nat.sub_lt hk0 Nat.one_pos⟩) = true) := by
  refine ⟨fun ⟨W, H, _, _, _, _, g, hg, i₀, j₀, hc⟩ ↦ ?_,
    fun ⟨_, f, hf, hS, hF⟩ ↦ ?_⟩
  · exact (periodicBorderSystem_core D' S F hk hsize g hg i₀ j₀ hc).2
  · obtain ⟨g, hg, hc⟩ := periodicBorderSystem_exists_of_valid D' S F hk f hf hS hF
    exact ⟨k + 1, k + 1, by omega, le_rfl, by omega, le_rfl,
      g, hg, ⟨0, by omega⟩, ⟨0, by omega⟩, hc⟩

end BorderProofs


/-- Pad a tiling system `D` by `pad` right columns and `pad` top rows so that valid
`(k + pad) × (k + pad)` tilings starting at `Sum.inl d₀` correspond bijectively to valid `k × k`
tilings of `D` starting at `d₀` (`0 < k`, `0 < pad`). -/
@[expose] def padTilingSystem (D : TilingSystem) (pad : ℕ) : TilingSystem where
  numTiles := D.numTiles + 2 * pad
  horiz a b :=
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | .inl d₁, .inl d₂ => D.horiz d₁ d₂
    | .inl _, .inr i => decide (i.1 = 0)
    | .inr i, .inr j =>
      if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
      else decide (j.1 = i.1 ∨ j.1 = 0)
    | _, _ => false
  vert a b :=
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | .inl d₁, .inl d₂ => D.vert d₁ d₂
    | .inl _, .inr i => decide (i.1 = pad)
    | .inr i, .inr j =>
      if i.1 < pad then decide (j.1 = i.1)
      else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
    | _, _ => false

/-- Definitional unfolding of `padTilingSystem`. -/
lemma padTilingSystem_def (D : TilingSystem) (pad : ℕ) :
    padTilingSystem D pad =
      { numTiles := D.numTiles + 2 * pad
        horiz := fun a b ↦
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | .inl d₁, .inl d₂ => D.horiz d₁ d₂
          | .inl _, .inr i => decide (i.1 = 0)
          | .inr i, .inr j =>
            if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
            else decide (j.1 = i.1 ∨ j.1 = 0)
          | _, _ => false
        vert := fun a b ↦
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | .inl d₁, .inl d₂ => D.vert d₁ d₂
          | .inl _, .inr i => decide (i.1 = pad)
          | .inr i, .inr j =>
            if i.1 < pad then decide (j.1 = i.1)
            else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
          | _, _ => false } := by
  unfold padTilingSystem; rfl

/-- Padding a tiling system by `pad` right columns and `pad` top rows preserves valid
`k × k` tilings starting at `d₀` (`0 < k`, `0 < pad`). -/
theorem padTilingSystem_valid_iff (D : TilingSystem) {k pad : ℕ} (hk : 0 < k) (hpad : 0 < pad)
    (d₀ : Fin D.numTiles) :
    (∃ f : Fin (k + pad) → Fin (k + pad) → Fin (padTilingSystem D pad).numTiles,
      IsValidTiling (padTilingSystem D pad) f ∧
      f ⟨0, by omega⟩ ⟨0, by omega⟩ = finSumFinEquiv (Sum.inl d₀)) ↔
    (∃ f : Fin k → Fin k → Fin D.numTiles,
      IsValidTiling D f ∧ f ⟨0, hk⟩ ⟨0, hk⟩ = d₀) := by
  refine ⟨fun ⟨g, hg, hg0⟩ ↦ ?_, fun ⟨f, hf, hf0⟩ ↦ ?_⟩
  · have hgv := (isValidTiling_def _ _).mp hg
    let c (x y : Fin (k + pad)) : Fin D.numTiles ⊕ Fin (2 * pad) := finSumFinEquiv.symm (g x y)
    have hc00 : c ⟨0, by omega⟩ ⟨0, by omega⟩ = .inl d₀ := by simp [c, hg0]
    have hIn : ∀ y (hy : y < k) x (hx : x < k),
        ∃ d : Fin D.numTiles, c ⟨x, by omega⟩ ⟨y, by omega⟩ = .inl d := by
      intro y hy x hx; induction x with
      | zero =>
        by_contra hnot
        have hall : ∀ m (hm : m ≤ y),
            ∃ d, c ⟨0, by omega⟩ ⟨m, by omega⟩ = .inl d := by
          intro m; induction m with
          | zero => intro _; exact ⟨d₀, hc00⟩
          | succ m ihm =>
            intro hm; obtain ⟨dB, hdB⟩ := ihm (by omega)
            have hv := hgv.2 ⟨0, by omega⟩ m (by omega)
            dsimp only [padTilingSystem] at hv
            change (match c _ _, c _ _ with
              | .inl d₁, .inl d₂ => D.vert d₁ d₂
              | .inl _, .inr i => decide (i.1 = pad)
              | .inr i, .inr j =>
                if i.1 < pad then decide (j.1 = i.1)
                else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
              | _, _ => false) = true at hv
            rw [hdB] at hv
            cases ht : c ⟨0, by omega⟩ ⟨m + 1, by omega⟩ with
            | inl dT => exact ⟨dT, rfl⟩
            | inr i0 =>
              simp only [ht, decide_eq_true_eq] at hv
              have hrun : ∀ s (hs_lt : s < pad) (hs_bound : m + 1 + s < k + pad),
                  c ⟨0, by omega⟩ ⟨m + 1 + s, hs_bound⟩ = .inr ⟨pad + s, by omega⟩ := by
                intro s; induction s with
                | zero =>
                  intro _ _; rw [fin_mk_eq rfl (by omega) (by omega), ht]
                  congr 1; exact Fin.ext (by omega)
                | succ s ihs =>
                  intro hs1 hbound; have hp := ihs (by omega) (by omega)
                  have hv' := hgv.2 ⟨0, by omega⟩ (m + 1 + s) (by omega)
                  dsimp only [padTilingSystem] at hv'
                  change (match c _ _, c _ _ with
                    | .inl d₁, .inl d₂ => D.vert d₁ d₂
                    | .inl _, .inr i => decide (i.1 = pad)
                    | .inr i, .inr j =>
                      if i.1 < pad then decide (j.1 = i.1)
                      else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
                    | _, _ => false) = true at hv'
                  rw [fin_mk_eq rfl (by omega) (by omega), hp,
                    fin_mk_eq (show m + 1 + s + 1 = m + 1 + (s + 1) by omega)
                      (by omega) hbound] at hv'
                  cases hnxt : c ⟨0, by omega⟩ ⟨m + 1 + (s + 1), hbound⟩ with
                  | inl _ => rw [hnxt] at hv'; simp at hv'
                  | inr j =>
                    rw [hnxt] at hv'
                    dsimp only at hv'
                    simp only [show ¬ (pad + s < pad) by omega, ↓reduceIte,
                      decide_eq_true_eq] at hv'
                    congr 1; exact Fin.ext (by dsimp; omega)
              have hlast := hrun (pad - 1) (by omega) (by omega)
              have hv_end := hgv.2 ⟨0, by omega⟩ (m + 1 + (pad - 1)) (by omega)
              dsimp only [padTilingSystem] at hv_end
              change (match c _ _, c _ _ with
                | .inl d₁, .inl d₂ => D.vert d₁ d₂
                | .inl _, .inr i => decide (i.1 = pad)
                | .inr i, .inr j =>
                  if i.1 < pad then decide (j.1 = i.1)
                  else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
                | _, _ => false) = true at hv_end
              rw [fin_mk_eq rfl (by omega) (by omega), hlast] at hv_end
              cases hafter : c ⟨0, by omega⟩ ⟨m + 1 + (pad - 1) + 1, by omega⟩ with
              | inl _ => rw [hafter] at hv_end; simp at hv_end
              | inr j =>
                rw [hafter] at hv_end
                dsimp only at hv_end
                simp only [show ¬ (pad + (pad - 1) < pad) by omega, ↓reduceIte,
                  decide_eq_true_eq] at hv_end
                omega
        exact hnot (hall y le_rfl)
      | succ x ihx =>
        obtain ⟨dL, hdL⟩ := ihx (by omega)
        have hh := hgv.1 x (by omega) ⟨y, by omega⟩
        dsimp only [padTilingSystem] at hh
        change (match c _ _, c _ _ with
          | .inl d₁, .inl d₂ => D.horiz d₁ d₂
          | .inl _, .inr i => decide (i.1 = 0)
          | .inr i, .inr j =>
            if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
            else decide (j.1 = i.1 ∨ j.1 = 0)
          | _, _ => false) = true at hh
        rw [hdL] at hh
        cases hr : c ⟨x + 1, by omega⟩ ⟨y, by omega⟩ with
        | inl dR => exact ⟨dR, rfl⟩
        | inr i0 =>
          simp only [hr, decide_eq_true_eq] at hh
          have hrun : ∀ s (hs_lt : s < pad) (hs_bound : x + 1 + s < k + pad),
              c ⟨x + 1 + s, hs_bound⟩ ⟨y, by omega⟩ = .inr ⟨s, by omega⟩ := by
            intro s; induction s with
            | zero =>
              intro _ _; rw [fin_mk_eq rfl (by omega) (by omega), hr]
              congr 1; exact Fin.ext (by omega)
            | succ s ihs =>
              intro hs1 hbound; have hp := ihs (by omega) (by omega)
              have hh' := hgv.1 (x + 1 + s) (by omega) ⟨y, by omega⟩
              dsimp only [padTilingSystem] at hh'
              change (match c _ _, c _ _ with
                | .inl d₁, .inl d₂ => D.horiz d₁ d₂
                | .inl _, .inr i => decide (i.1 = 0)
                | .inr i, .inr j =>
                  if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
                  else decide (j.1 = i.1 ∨ j.1 = 0)
                | _, _ => false) = true at hh'
              rw [fin_mk_eq rfl (by omega) (by omega), hp,
                fin_mk_eq (show x + 1 + s + 1 = x + 1 + (s + 1) by omega)
                  (by omega) hbound] at hh'
              cases hnxt : c ⟨x + 1 + (s + 1), hbound⟩ ⟨y, by omega⟩ with
              | inl _ => rw [hnxt] at hh'; simp at hh'
              | inr j =>
                rw [hnxt] at hh'
                simp only [show s < pad by omega, ↓reduceIte, decide_eq_true_eq] at hh'
                congr 1; exact Fin.ext hh'.1
          have hlast := hrun (pad - 1) (by omega) (by omega)
          have hh_end := hgv.1 (x + 1 + (pad - 1)) (by omega) ⟨y, by omega⟩
          dsimp only [padTilingSystem] at hh_end
          change (match c _ _, c _ _ with
            | .inl d₁, .inl d₂ => D.horiz d₁ d₂
            | .inl _, .inr i => decide (i.1 = 0)
            | .inr i, .inr j =>
              if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
              else decide (j.1 = i.1 ∨ j.1 = 0)
            | _, _ => false) = true at hh_end
          rw [fin_mk_eq rfl (by omega) (by omega), hlast] at hh_end
          cases hafter : c ⟨x + 1 + (pad - 1) + 1, by omega⟩ ⟨y, by omega⟩ with
          | inl _ => rw [hafter] at hh_end; simp at hh_end
          | inr j =>
            rw [hafter] at hh_end
            simp only [show pad - 1 < pad by omega, ↓reduceIte, decide_eq_true_eq] at hh_end
            omega
    let f (x y : Fin k) : Fin D.numTiles := Classical.choose (hIn y.1 y.2 x.1 x.2)
    have hf_eq : ∀ x y : Fin k, c ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ = .inl (f x y) :=
      fun x y ↦ Classical.choose_spec (hIn y.1 y.2 x.1 x.2)
    refine ⟨f, ?_, ?_⟩
    · rw [isValidTiling_def]
      refine ⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩
      · have hh := hgv.1 m (by omega) ⟨n.1, by omega⟩
        dsimp only [padTilingSystem] at hh
        change (match c _ _, c _ _ with
          | .inl d₁, .inl d₂ => D.horiz d₁ d₂
          | .inl _, .inr i => decide (i.1 = 0)
          | .inr i, .inr j =>
            if i.1 < pad then decide (j.1 = i.1 + 1 ∧ j.1 < pad)
            else decide (j.1 = i.1 ∨ j.1 = 0)
          | _, _ => false) = true at hh
        rw [hf_eq ⟨m, by omega⟩ n, hf_eq ⟨m + 1, hm⟩ n] at hh; exact hh
      · have hv := hgv.2 ⟨m.1, by omega⟩ n (by omega)
        dsimp only [padTilingSystem] at hv
        change (match c _ _, c _ _ with
          | .inl d₁, .inl d₂ => D.vert d₁ d₂
          | .inl _, .inr i => decide (i.1 = pad)
          | .inr i, .inr j =>
            if i.1 < pad then decide (j.1 = i.1)
            else decide (j.1 = i.1 + 1 ∧ j.1 < 2 * pad)
          | _, _ => false) = true at hv
        rw [hf_eq m ⟨n, by omega⟩, hf_eq m ⟨n + 1, hn⟩] at hv; exact hv
    · have h0 := hf_eq ⟨0, hk⟩ ⟨0, hk⟩
      rw [hc00, Sum.inl.injEq] at h0; exact h0.symm
  · have hfv := (isValidTiling_def _ _).mp hf
    let g (x y : Fin (k + pad)) : Fin (padTilingSystem D pad).numTiles :=
      finSumFinEquiv (if hx : x.1 < k then
        if hy : y.1 < k then .inl (f ⟨x.1, hx⟩ ⟨y.1, hy⟩)
        else .inr ⟨pad + (y.1 - k), by omega⟩
      else .inr ⟨x.1 - k, by omega⟩)
    refine ⟨g, ?_, ?_⟩
    · rw [isValidTiling_def]
      refine ⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩
      · dsimp only [g, padTilingSystem]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        by_cases hm1 : m + 1 < k
        · by_cases hn1 : n.1 < k
          · simp only [hm1, show m < k by omega, hn1, ↓reduceDIte]
            exact hfv.1 m hm1 ⟨n.1, hn1⟩
          · simp [hm1, show m < k by omega, hn1]
        · by_cases hm0 : m < k
          · by_cases hn1 : n.1 < k <;> simp [hm1, hm0, hn1, show m + 1 - k = 0 by omega]
          · simp only [hm1, hm0, ↓reduceDIte, show m - k < pad by omega, ↓reduceIte,
              decide_eq_true_eq]
            omega
      · dsimp only [g, padTilingSystem]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        by_cases hm1 : m.1 < k
        · by_cases hn1 : n + 1 < k
          · simp only [hm1, hn1, show n < k by omega, ↓reduceDIte]
            exact hfv.2 ⟨m.1, hm1⟩ n hn1
          · by_cases hn0 : n < k
            · simp [hm1, hn1, hn0]
            · simp only [hm1, hn1, hn0, ↓reduceDIte, show ¬ (pad + (n - k) < pad) by omega,
                ↓reduceIte, decide_eq_true_eq]
              omega
        · simp only [hm1, ↓reduceDIte, show m.1 - k < pad by omega, ↓reduceIte]
          simp
    · simp only [g, hk, ↓reduceDIte]; rw [hf0]

/-- Normalize a `BinaryBoundedTilingInst` of positive size to have `6 ≤ size` by padding small
instances (`1 ≤ size < 6`) by `6` cells. -/
@[expose] def normalizeBinaryInst (inst : BinaryBoundedTilingInst) : BinaryBoundedTilingInst :=
  if 6 ≤ inst.size then inst
  else
    { D := padTilingSystem inst.D 6
      startTile := finSumFinEquiv (Sum.inl inst.startTile)
      size := inst.size + 6 }

/-- Definitional unfolding of `normalizeBinaryInst`. -/
lemma normalizeBinaryInst_def (inst : BinaryBoundedTilingInst) :
    normalizeBinaryInst inst =
      if 6 ≤ inst.size then inst
      else
        { D := padTilingSystem inst.D 6
          startTile := finSumFinEquiv (Sum.inl inst.startTile)
          size := inst.size + 6 } := by
  unfold normalizeBinaryInst; rfl

/-- Padding small positive-size instances (`1 ≤ size < 6`) preserves membership in
`binaryBoundedTilingLang`. -/
theorem mem_binaryBoundedTilingLang_iff_normalizeBinaryInst
    {inst : BinaryBoundedTilingInst} (h0 : inst.size ≠ 0) :
    inst ∈ binaryBoundedTilingLang ↔ normalizeBinaryInst inst ∈ binaryBoundedTilingLang := by
  unfold normalizeBinaryInst
  by_cases h6 : 6 ≤ inst.size
  · simp [h6]
  · simp only [h6, ↓reduceIte, mem_binaryBoundedTilingLang_iff]
    refine ⟨fun ⟨hk, f, hf, hf0⟩ ↦ ?_, fun ⟨_, f, hf, hf0⟩ ↦ ?_⟩
    · obtain ⟨g, hg, hg0⟩ := (padTilingSystem_valid_iff inst.D hk (by decide : 0 < 6)
        inst.startTile).mpr ⟨f, hf, hf0⟩
      exact ⟨by omega, g, hg, hg0⟩
    · obtain ⟨f', hf', hf'0⟩ := (padTilingSystem_valid_iff inst.D (by omega : 0 < inst.size)
        (by decide : 0 < 6) inst.startTile).mp ⟨f, hf, hf0⟩
      exact ⟨by omega, f', hf', hf'0⟩

section ArithmeticAdjacency

open Computability

private lemma encodeBinaryNat_getD_eq_testBit (n p : ℕ) :
    (encodeBinaryNat n).getD p false = n.testBit p := by
  induction p generalizing n with
  | zero =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · by_cases hk : k = 0
      · subst hk; rw [encodeBinaryNat_zero]; simp
      · rw [encodeBinaryNat_def, Nat.bit0_bits k hk]
        simp [Nat.testBit_zero]
    · rw [encodeBinaryNat_def, Nat.bit1_bits k]
      simp [Nat.testBit_zero]
  | succ p ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · by_cases hk : k = 0
      · subst hk; rw [encodeBinaryNat_zero]; simp
      · rw [encodeBinaryNat_def, Nat.bit0_bits k hk, List.getD_cons_succ,
          ← encodeBinaryNat_def, ih, Nat.testBit_succ,
          Nat.mul_div_cancel_left _ (by decide)]
    · rw [encodeBinaryNat_def, Nat.bit1_bits k, List.getD_cons_succ,
        ← encodeBinaryNat_def, ih, Nat.testBit_succ,
        show (2 * k + 1) / 2 = k by omega]

/-- Arithmetic formula for `counterHorizTile` on natural-number tile indices `c₁, c₂`. -/
def counterHorizOfNat (b c₁ c₂ : ℕ) : Bool :=
  let isUL (n : ℕ) := decide (n = 0 ∨ 40 + 2 * b ≤ n)
  let isBR (n : ℕ) := decide (n = 1)
  let isStar (n : ℕ) := decide (n = 2)
  let isBody (n : ℕ) := decide (3 ≤ n ∧ n < 39)
  let isPad (n : ℕ) := decide (39 ≤ n ∧ n < 39 + b)
  let isInit (n : ℕ) := decide (39 + b ≤ n ∧ n < 40 + 2 * b)
  let aIdx (n : ℕ) := (n - 3) / 12
  let rIdx (n : ℕ) := ((n - 3) / 4) % 3
  let inBw (n : ℕ) := decide (((n - 3) / 2) % 2 = 1)
  let bw (n : ℕ) := decide ((n - 3) % 2 = 1)
  (isUL c₁ && isUL c₂) ||
  (isUL c₁ && isPad c₂) ||
  (isUL c₁ && isInit c₂ && decide (c₂ - (39 + b) = 0)) ||
  (isUL c₁ && isBody c₂ && decide (aIdx c₂ = 0 ∧ rIdx c₂ ≠ 0 ∧ inBw c₂ = false ∧ bw c₂ = false)) ||
  (isInit c₁ && isInit c₂ && decide ((c₁ - (39 + b)) + 1 = c₂ - (39 + b))) ||
  (isBody c₁ && isBody c₂ &&
    decide (rIdx c₁ ≠ 0 ∧ aIdx c₂ ≠ 0 ∧ rIdx c₁ = aIdx c₂ ∧ inBw c₁ = bw c₂)) ||
  (isBody c₁ && isBR c₂ && decide (rIdx c₁ = 0)) ||
  (isStar c₁ && isBody c₂ && decide (aIdx c₂ = 2 ∧ bw c₂ = true)) ||
  (isBR c₁ && isBR c₂)

/-- Definitional unfolding of `counterHorizOfNat`. -/
lemma counterHorizOfNat_def (b c₁ c₂ : ℕ) :
    counterHorizOfNat b c₁ c₂ =
      let isUL (n : ℕ) := decide (n = 0 ∨ 40 + 2 * b ≤ n)
      let isBR (n : ℕ) := decide (n = 1)
      let isStar (n : ℕ) := decide (n = 2)
      let isBody (n : ℕ) := decide (3 ≤ n ∧ n < 39)
      let isPad (n : ℕ) := decide (39 ≤ n ∧ n < 39 + b)
      let isInit (n : ℕ) := decide (39 + b ≤ n ∧ n < 40 + 2 * b)
      let aIdx (n : ℕ) := (n - 3) / 12
      let rIdx (n : ℕ) := ((n - 3) / 4) % 3
      let inBw (n : ℕ) := decide (((n - 3) / 2) % 2 = 1)
      let bw (n : ℕ) := decide ((n - 3) % 2 = 1)
      (isUL c₁ && isUL c₂) ||
      (isUL c₁ && isPad c₂) ||
      (isUL c₁ && isInit c₂ && decide (c₂ - (39 + b) = 0)) ||
      (isUL c₁ && isBody c₂ &&
        decide (aIdx c₂ = 0 ∧ rIdx c₂ ≠ 0 ∧ inBw c₂ = false ∧ bw c₂ = false)) ||
      (isInit c₁ && isInit c₂ && decide ((c₁ - (39 + b)) + 1 = c₂ - (39 + b))) ||
      (isBody c₁ && isBody c₂ &&
        decide (rIdx c₁ ≠ 0 ∧ aIdx c₂ ≠ 0 ∧ rIdx c₁ = aIdx c₂ ∧ inBw c₁ = bw c₂)) ||
      (isBody c₁ && isBR c₂ && decide (rIdx c₁ = 0)) ||
      (isStar c₁ && isBody c₂ && decide (aIdx c₂ = 2 ∧ bw c₂ = true)) ||
      (isBR c₁ && isBR c₂) := by
  unfold counterHorizOfNat; rfl

/-- Arithmetic formula for `counterVertTile` parameterized by little-endian bit list `cBits`. -/
def counterVertOfNat (b : ℕ) (cBits : List Bool) (c₁ c₂ : ℕ) : Bool :=
  let isUL (n : ℕ) := decide (n = 0 ∨ 40 + 2 * b ≤ n)
  let isBR (n : ℕ) := decide (n = 1)
  let isStar (n : ℕ) := decide (n = 2)
  let isBody (n : ℕ) := decide (3 ≤ n ∧ n < 39)
  let isPad (n : ℕ) := decide (39 ≤ n ∧ n < 39 + b)
  let isInit (n : ℕ) := decide (39 + b ≤ n ∧ n < 40 + 2 * b)
  let aIdx (n : ℕ) := (n - 3) / 12
  let rIdx (n : ℕ) := ((n - 3) / 4) % 3
  let inBw (n : ℕ) := decide (((n - 3) / 2) % 2 = 1)
  let bw (n : ℕ) := decide ((n - 3) % 2 = 1)
  let step (aBot bit inBw₁ bw₁ r₁ : Bool) : Bool :=
    decide (aBot = xor bit inBw₁ ∧ bw₁ = (!bit && inBw₁) ∧ (r₁ → inBw₁ = true))
  (isUL c₁ && isUL c₂) ||
  (isPad c₁ && isPad c₂ && decide ((c₁ - 39) + 1 = c₂ - 39)) ||
  (isInit c₁ && isPad c₂ && decide (c₁ - (39 + b) = b ∧ c₂ - 39 = 0)) ||
  (isInit c₁ && isUL c₂ && decide (c₁ - (39 + b) < b)) ||
  (isBody c₁ && isUL c₂ && decide (aIdx c₁ = 0 ∧ rIdx c₁ ≠ 0 ∧ inBw c₁ = false ∧ bw c₁ = false)) ||
  (isStar c₁ && isUL c₂) ||
  (isBody c₁ && isInit c₂ && decide (aIdx c₁ ≠ 0 ∧ c₂ - (39 + b) < b) &&
    step (decide (aIdx c₁ = 2)) (cBits.getD (b - ((c₂ - (39 + b)) + 1)) false)
      (inBw c₁) (bw c₁) (decide (rIdx c₁ = 0))) ||
  (isBR c₁ && isInit c₂ && decide (c₂ - (39 + b) = b)) ||
  (isBody c₁ && isBody c₂ && decide (aIdx c₁ ≠ 0 ∧ rIdx c₂ ≠ 0) &&
    step (decide (aIdx c₁ = 2)) (decide (rIdx c₂ = 2))
      (inBw c₁) (bw c₁) (decide (rIdx c₁ = 0))) ||
  (isBR c₁ && isBody c₂ && decide (rIdx c₂ = 0)) ||
  (isBR c₁ && isBR c₂)

/-- Definitional unfolding of `counterVertOfNat`. -/
lemma counterVertOfNat_def (b : ℕ) (cBits : List Bool) (c₁ c₂ : ℕ) :
    counterVertOfNat b cBits c₁ c₂ =
      let isUL (n : ℕ) := decide (n = 0 ∨ 40 + 2 * b ≤ n)
      let isBR (n : ℕ) := decide (n = 1)
      let isStar (n : ℕ) := decide (n = 2)
      let isBody (n : ℕ) := decide (3 ≤ n ∧ n < 39)
      let isPad (n : ℕ) := decide (39 ≤ n ∧ n < 39 + b)
      let isInit (n : ℕ) := decide (39 + b ≤ n ∧ n < 40 + 2 * b)
      let aIdx (n : ℕ) := (n - 3) / 12
      let rIdx (n : ℕ) := ((n - 3) / 4) % 3
      let inBw (n : ℕ) := decide (((n - 3) / 2) % 2 = 1)
      let bw (n : ℕ) := decide ((n - 3) % 2 = 1)
      let step (aBot bit inBw₁ bw₁ r₁ : Bool) : Bool :=
        decide (aBot = xor bit inBw₁ ∧ bw₁ = (!bit && inBw₁) ∧ (r₁ → inBw₁ = true))
      (isUL c₁ && isUL c₂) ||
      (isPad c₁ && isPad c₂ && decide ((c₁ - 39) + 1 = c₂ - 39)) ||
      (isInit c₁ && isPad c₂ && decide (c₁ - (39 + b) = b ∧ c₂ - 39 = 0)) ||
      (isInit c₁ && isUL c₂ && decide (c₁ - (39 + b) < b)) ||
      (isBody c₁ && isUL c₂ &&
        decide (aIdx c₁ = 0 ∧ rIdx c₁ ≠ 0 ∧ inBw c₁ = false ∧ bw c₁ = false)) ||
      (isStar c₁ && isUL c₂) ||
      (isBody c₁ && isInit c₂ && decide (aIdx c₁ ≠ 0 ∧ c₂ - (39 + b) < b) &&
        step (decide (aIdx c₁ = 2)) (cBits.getD (b - ((c₂ - (39 + b)) + 1)) false)
          (inBw c₁) (bw c₁) (decide (rIdx c₁ = 0))) ||
      (isBR c₁ && isInit c₂ && decide (c₂ - (39 + b) = b)) ||
      (isBody c₁ && isBody c₂ && decide (aIdx c₁ ≠ 0 ∧ rIdx c₂ ≠ 0) &&
        step (decide (aIdx c₁ = 2)) (decide (rIdx c₂ = 2))
          (inBw c₁) (bw c₁) (decide (rIdx c₁ = 0))) ||
      (isBR c₁ && isBody c₂ && decide (rIdx c₂ = 0)) ||
      (isBR c₁ && isBR c₂) := by
  unfold counterVertOfNat; rfl

private lemma optBoolOfIdx_eq_none_iff {k : ℕ} : optBoolOfIdx k = none ↔ k = 0 := by
  cases k with
  | zero => simp [optBoolOfIdx_def]
  | succ n => cases n <;> simp [optBoolOfIdx_def]

private lemma optBoolOfIdx_isSome_iff {k : ℕ} : (optBoolOfIdx k).isSome ↔ k ≠ 0 := by
  cases k with
  | zero => simp [optBoolOfIdx_def]
  | succ n => cases n <;> simp [optBoolOfIdx_def]

private lemma counterHorizTile_body_body {b : ℕ} (r₁Idx a₂Idx : ℕ)
    (hr1 : r₁Idx < 3) (ha2 : a₂Idx < 3) (a₁ r₂ : Option Bool) (inBw₁ bw₁ inBw₂ bw₂ : Bool) :
    counterHorizTile (b := b) (.body a₁ (optBoolOfIdx r₁Idx) inBw₁ bw₁)
      (.body (optBoolOfIdx a₂Idx) r₂ inBw₂ bw₂) =
    decide (r₁Idx ≠ 0 ∧ a₂Idx ≠ 0 ∧ r₁Idx = a₂Idx ∧ inBw₁ = bw₂) := by
  interval_cases r₁Idx <;> interval_cases a₂Idx <;>
    simp [optBoolOfIdx_def, counterHorizTile_def]

private lemma counterHorizTile_blankUL_body {b : ℕ} (a₂Idx r₂Idx : ℕ) (inBw₂ bw₂ : Bool) :
    counterHorizTile (b := b) .blankUL
      (.body (optBoolOfIdx a₂Idx) (optBoolOfIdx r₂Idx) inBw₂ bw₂) =
    decide (a₂Idx = 0 ∧ r₂Idx ≠ 0 ∧ inBw₂ = false ∧ bw₂ = false) := by
  simp [counterHorizTile_def, optBoolOfIdx_eq_none_iff, optBoolOfIdx_isSome_iff]

private lemma counterHorizTile_body_blankBR {b : ℕ} (a₁ : Option Bool) (r₁Idx : ℕ)
    (inBw₁ bw₁ : Bool) :
    counterHorizTile (b := b) (.body a₁ (optBoolOfIdx r₁Idx) inBw₁ bw₁) .blankBR =
    decide (r₁Idx = 0) := by
  cases r₁Idx with
  | zero => simp [optBoolOfIdx_def, counterHorizTile_def]
  | succ n => cases n <;> simp [optBoolOfIdx_def, counterHorizTile_def]

private lemma counterHorizTile_star_body {b : ℕ} (a₂Idx : ℕ) (ha2 : a₂Idx < 3)
    (r₂ : Option Bool) (inBw₂ bw₂ : Bool) :
    counterHorizTile (b := b) .star (.body (optBoolOfIdx a₂Idx) r₂ inBw₂ bw₂) =
    decide (a₂Idx = 2 ∧ bw₂ = true) := by
  interval_cases a₂Idx <;> simp [optBoolOfIdx_def, counterHorizTile_def]

private lemma counterVertTile_body_blankUL {b k' : ℕ} (a₁Idx r₁Idx : ℕ)
    (inBw₁ bw₁ : Bool) :
    counterVertTile (b := b) k'
      (.body (optBoolOfIdx a₁Idx) (optBoolOfIdx r₁Idx) inBw₁ bw₁) .blankUL =
    decide (a₁Idx = 0 ∧ r₁Idx ≠ 0 ∧ inBw₁ = false ∧ bw₁ = false) := by
  simp [counterVertTile_def, optBoolOfIdx_eq_none_iff, optBoolOfIdx_isSome_iff]

private lemma counterVertTile_body_init {b k' : ℕ} (a₁Idx r₁Idx : ℕ)
    (ha1 : a₁Idx < 3) (hr1 : r₁Idx < 3) (inBw₁ bw₁ : Bool) (j : Fin (b + 1)) :
    counterVertTile (b := b) k'
      (.body (optBoolOfIdx a₁Idx) (optBoolOfIdx r₁Idx) inBw₁ bw₁) (.init j) =
    (decide (a₁Idx ≠ 0 ∧ j.1 < b) &&
      let bit := (encodeBinaryNat k').getD (b - (j.1 + 1)) false
      let aBot := decide (a₁Idx = 2)
      decide (aBot = xor bit inBw₁ ∧ bw₁ = (!bit && inBw₁) ∧
        (decide (r₁Idx = 0) → inBw₁ = true))) := by
  interval_cases a₁Idx <;> interval_cases r₁Idx <;>
    by_cases hjb : j.1 < b <;>
    simp [optBoolOfIdx_def, counterVertTile_def, hjb, ← encodeBinaryNat_getD_eq_testBit]

private lemma counterVertTile_body_body {b k' : ℕ} (a₁Idx r₁Idx r₂Idx : ℕ)
    (ha1 : a₁Idx < 3) (hr1 : r₁Idx < 3) (hr2 : r₂Idx < 3)
    (a₂ : Option Bool) (inBw₁ bw₁ inBw₂ bw₂ : Bool) :
    counterVertTile (b := b) k'
      (.body (optBoolOfIdx a₁Idx) (optBoolOfIdx r₁Idx) inBw₁ bw₁)
      (.body a₂ (optBoolOfIdx r₂Idx) inBw₂ bw₂) =
    (decide (a₁Idx ≠ 0 ∧ r₂Idx ≠ 0) &&
      let bit := decide (r₂Idx = 2)
      let aBot := decide (a₁Idx = 2)
      decide (aBot = xor bit inBw₁ ∧ bw₁ = (!bit && inBw₁) ∧
        (decide (r₁Idx = 0) → inBw₁ = true))) := by
  interval_cases a₁Idx <;> interval_cases r₁Idx <;> interval_cases r₂Idx <;>
    simp [optBoolOfIdx_def, counterVertTile_def]

private lemma counterVertTile_blankBR_body {b k' : ℕ} (a₂ : Option Bool)
    (r₂Idx : ℕ) (inBw₂ bw₂ : Bool) :
    counterVertTile (b := b) k' .blankBR (.body a₂ (optBoolOfIdx r₂Idx) inBw₂ bw₂) =
    decide (r₂Idx = 0) := by
  cases r₂Idx with
  | zero => simp [optBoolOfIdx_def, counterVertTile_def]
  | succ n => cases n <;> simp [optBoolOfIdx_def, counterVertTile_def]

private lemma counterTileOfNat_eq_blankUL_iff {b n : ℕ} (h : n = 0 ∨ 40 + 2 * b ≤ n) :
    counterTileOfNat b n = .blankUL := by
  rw [counterTileOfNat_def]
  rcases h with rfl | hge
  · rfl
  · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show ¬ (n < 39) by omega, show ¬ (n < 39 + b) by omega,
      show ¬ (n < 39 + b + (b + 1)) by omega]

private lemma counterTileOfNat_eq_blankBR {b : ℕ} : counterTileOfNat b 1 = .blankBR := by
  rw [counterTileOfNat_def]; rfl

private lemma counterTileOfNat_eq_star {b : ℕ} : counterTileOfNat b 2 = .star := by
  rw [counterTileOfNat_def]; rfl

private lemma counterTileOfNat_eq_body {b n : ℕ} (h3 : 3 ≤ n) (h39 : n < 39) :
    counterTileOfNat b n =
      .body (optBoolOfIdx ((n - 3) / 12)) (optBoolOfIdx (((n - 3) / 4) % 3))
        (decide (((n - 3) / 2) % 2 = 1)) (decide ((n - 3) % 2 = 1)) := by
  rw [counterTileOfNat_def]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, h39, boolOfIdx_def]

private lemma counterTileOfNat_eq_pad {b n : ℕ} (h39 : 39 ≤ n) (hb : n < 39 + b) :
    counterTileOfNat b n = .pad ⟨n - 39, by omega⟩ := by
  rw [counterTileOfNat_def]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show ¬ (n < 39) by omega, hb]

private lemma counterTileOfNat_eq_init {b n : ℕ} (hb : 39 + b ≤ n) (hi : n < 40 + 2 * b) :
    counterTileOfNat b n = .init ⟨n - (39 + b), by omega⟩ := by
  rw [counterTileOfNat_def]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
    show ¬ (n < 39) by omega, show ¬ (n < 39 + b) by omega,
    show n < 39 + b + (b + 1) by omega]

private inductive CounterRegime (b n : ℕ) : Type
  | ul (h : n = 0 ∨ 40 + 2 * b ≤ n)
  | br (h : n = 1)
  | star (h : n = 2)
  | body (h1 : 3 ≤ n) (h2 : n < 39)
  | pad (h1 : 39 ≤ n) (h2 : n < 39 + b)
  | init (h1 : 39 + b ≤ n) (h2 : n < 40 + 2 * b)

private def classifyCounterRegime (b n : ℕ) : CounterRegime b n :=
  if h0 : n = 0 then .ul (Or.inl h0)
  else if h1 : n = 1 then .br h1
  else if h2 : n = 2 then .star h2
  else if h39 : n < 39 then .body (by omega) h39
  else if hb : n < 39 + b then .pad (by omega) hb
  else if hi : n < 40 + 2 * b then .init (by omega) hi
  else .ul (Or.inr (by omega))

private lemma regime_tags_of_counterRegime {b n : ℕ} (r : CounterRegime b n) :
    (decide (n = 0 ∨ 40 + 2 * b ≤ n) = match r with | .ul _ => true | _ => false) ∧
    (decide (n = 1) = match r with | .br _ => true | _ => false) ∧
    (decide (n = 2) = match r with | .star _ => true | _ => false) ∧
    (decide (3 ≤ n ∧ n < 39) = match r with | .body _ _ => true | _ => false) ∧
    (decide (39 ≤ n ∧ n < 39 + b) = match r with | .pad _ _ => true | _ => false) ∧
    (decide (39 + b ≤ n ∧ n < 40 + 2 * b) = match r with | .init _ _ => true | _ => false) := by
  cases r with
  | ul h => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  | br h => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h] <;> omega
  | star h => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h] <;> omega
  | body h1 h2 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  | pad h1 h2 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega
  | init h1 h2 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

private lemma counterTileOfNat_of_regime {b n : ℕ} (r : CounterRegime b n) :
    counterTileOfNat b n =
      match r with
      | .ul _ => .blankUL
      | .br _ => .blankBR
      | .star _ => .star
      | .body _ _ =>
        .body (optBoolOfIdx ((n - 3) / 12)) (optBoolOfIdx (((n - 3) / 4) % 3))
          (decide (((n - 3) / 2) % 2 = 1)) (decide ((n - 3) % 2 = 1))
      | .pad _ _ => .pad ⟨n - 39, by cases r <;> omega⟩
      | .init _ _ => .init ⟨n - (39 + b), by cases r <;> omega⟩ := by
  cases r with
  | ul h => exact counterTileOfNat_eq_blankUL_iff h
  | br h => rw [counterTileOfNat_def]; simp [h]
  | star h => rw [counterTileOfNat_def]; simp [h]
  | body h1 h2 => exact counterTileOfNat_eq_body h1 h2
  | pad h1 h2 => exact counterTileOfNat_eq_pad h1 h2
  | init h1 h2 => exact counterTileOfNat_eq_init h1 h2

/-- Equivalence between `counterHorizOfNat` and `counterHorizTile`. -/
theorem counterHorizOfNat_eq_counterHorizTile (b c₁ c₂ : ℕ) :
    counterHorizOfNat b c₁ c₂ =
      counterHorizTile (counterTileOfNat b c₁) (counterTileOfNat b c₂) := by
  let r₁ := classifyCounterRegime b c₁
  let r₂ := classifyCounterRegime b c₂
  obtain ⟨u1, b1, s1, bo1, _, i1⟩ := regime_tags_of_counterRegime r₁
  obtain ⟨u2, b2, _, bo2, p2, i2⟩ := regime_tags_of_counterRegime r₂
  rw [counterHorizOfNat_def]; dsimp only
  simp only [u1, b1, s1, bo1, i1, u2, b2, bo2, p2, i2,
    counterTileOfNat_of_regime r₁, counterTileOfNat_of_regime r₂]
  cases r₁ <;> cases r₂ <;> first
    | (rw [counterHorizTile_blankUL_body]; simp)
    | (rw [counterHorizTile_star_body _ (by omega)]; simp)
    | (rw [counterHorizTile_body_blankBR]; simp)
    | (rw [counterHorizTile_body_body _ _ (by omega) (by omega)]; simp)
    | (rw [counterHorizTile_def]; simp)

/-- Equivalence between `counterVertOfNat b (encodeBinaryNat k')` and `counterVertTile k'`. -/
theorem counterVertOfNat_eq_counterVertTile (b k' c₁ c₂ : ℕ) :
    counterVertOfNat b (encodeBinaryNat k') c₁ c₂ =
      counterVertTile k' (counterTileOfNat b c₁) (counterTileOfNat b c₂) := by
  let r₁ := classifyCounterRegime b c₁
  let r₂ := classifyCounterRegime b c₂
  obtain ⟨u1, b1, s1, bo1, p1, i1⟩ := regime_tags_of_counterRegime r₁
  obtain ⟨u2, b2, _, bo2, p2, i2⟩ := regime_tags_of_counterRegime r₂
  rw [counterVertOfNat_def]; dsimp only
  simp only [u1, b1, s1, bo1, p1, i1, u2, b2, bo2, p2, i2,
    counterTileOfNat_of_regime r₁, counterTileOfNat_of_regime r₂]
  cases r₁ <;> cases r₂ <;> first
    | (rw [counterVertTile_blankBR_body]; simp)
    | (rw [counterVertTile_body_blankUL]; simp)
    | (rw [counterVertTile_body_body _ _ _ (by omega) (by omega) (by omega)]; simp)
    | (rw [counterVertTile_body_init _ _ (by omega) (by omega)]; simp)
    | (rw [counterVertTile_def]; simp)

end ArithmeticAdjacency

end Papers.arxiv_2408_02550
