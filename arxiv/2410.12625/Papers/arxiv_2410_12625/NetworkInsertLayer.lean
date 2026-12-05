module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12625.LayerInsertion
public import Papers.arxiv_2410_12625.NetworkChain

/-!
# Algorithms 2 and 3: Inserting a New Layer into a Multilayer Perceptron

This module formalizes Algorithms 2 and 3 (`\label{alg_insert_layer_pre}` and
`\label{alg_insert_layer_post}`) of Appendix A in
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`):
1. Option 1 (`insertLayerPreWidth`, `insertLayerPreAct`, `insertLayerPreParams`,
   `insertLayerPreBeta`, `evalChain_insertLayerPre_of_mem`, `evalChain_insertLayerPre_training`,
   `insertLayerPreSpec`, `mlpspec_realize_insertLayerPre`): inserting a new hidden layer of width
   `B * nHat j.castSucc` before layer `j`'s affine map using an activation summing the identity.
2. Option 2 (`insertLayerPostWidth`, `insertLayerPostAct`, `insertLayerPostParams`,
   `insertLayerPostBeta`, `evalChain_insertLayerPost_of_mem`, `evalChain_insertLayerPost_training`,
   `insertLayerPostSpec`, `mlpspec_realize_insertLayerPost`): inserting a new hidden layer of width
   `B * nHat j.succ` after layer `j`'s affine pre-activation using an activation summing the
   identity.

## Main declarations

- **Pre-insertion (Algorithm 2)**: `Papers.arxiv_2410_12625.insertLayerPreWidth`,
  `Papers.arxiv_2410_12625.insertLayerPreAct`, `Papers.arxiv_2410_12625.insertLayerPreParams`,
  `Papers.arxiv_2410_12625.evalChain_insertLayerPre_of_mem`,
  `Papers.arxiv_2410_12625.insertLayerPreBeta`,
  `Papers.arxiv_2410_12625.evalChain_insertLayerPre_training`,
  `Papers.arxiv_2410_12625.insertLayerPreSpec`,
  `Papers.arxiv_2410_12625.mlpspec_realize_insertLayerPre`.
- **Post-insertion (Algorithm 3)**: `Papers.arxiv_2410_12625.insertLayerPostWidth`,
  `Papers.arxiv_2410_12625.insertLayerPostAct`, `Papers.arxiv_2410_12625.insertLayerPostParams`,
  `Papers.arxiv_2410_12625.evalChain_insertLayerPost_of_mem`,
  `Papers.arxiv_2410_12625.insertLayerPostBeta`,
  `Papers.arxiv_2410_12625.evalChain_insertLayerPost_training`,
  `Papers.arxiv_2410_12625.insertLayerPostSpec`,
  `Papers.arxiv_2410_12625.mlpspec_realize_insertLayerPost`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Appendix A (`\label{alg_insert_layer_pre}`, lines 782–825): `insertLayerPreWidth`,
  `insertLayerPreAct`, `insertLayerPreParams`, `evalChain_insertLayerPre_of_mem`,
  `insertLayerPreBeta`, `evalChain_insertLayerPre_training`, `mlpspec_realize_insertLayerPre`.
- Appendix A (`\label{alg_insert_layer_post}`, lines 827–870): `insertLayerPostWidth`,
  `insertLayerPostAct`, `insertLayerPostParams`, `evalChain_insertLayerPost_of_mem`,
  `insertLayerPostBeta`, `evalChain_insertLayerPost_training`, `mlpspec_realize_insertLayerPost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12625

open Matrix TauCeti.Neuromanifold

/-! ### Private Shared Layer-Insertion Infrastructure -/

section InsertCommon

variable {m_L : ℕ}

private def reindexLayerParam {n₀ n₁ m₀ m₁ : ℕ} (h₀ : m₀ = n₀) (h₁ : m₁ = n₁)
    (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) :
    Matrix (Fin m₁) (Fin m₀) ℝ × (Fin m₁ → ℝ) :=
  (p.1.submatrix (Fin.cast h₁) (Fin.cast h₀), p.2 ∘ Fin.cast h₁)

private lemma layerOp_reindexLayerParam {n₀ n₁ m₀ m₁ : ℕ} (h₀ : m₀ = n₀) (h₁ : m₁ = n₁)
    (σ : ℝ → ℝ) (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ))
    {x' : Fin m₀ → ℝ} {x : Fin n₀ → ℝ} (hx : ∀ i : Fin m₀, x' i = x (Fin.cast h₀ i))
    (r : Fin m₁) : layerOp σ (reindexLayerParam h₀ h₁ p).1 (reindexLayerParam h₀ h₁ p).2 x' r =
      layerOp σ p.1 p.2 x (Fin.cast h₁ r) := by
  subst h₀; subst h₁; rw [show x' = x from funext hx]; rfl

private def insertWidth (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    (i : Fin (m_L + 2)) : ℕ :=
  if hi : i.val ≤ j.val then nHat ⟨i.val, Nat.lt_succ_of_le (hi.trans (Nat.le_of_lt j.isLt))⟩
  else if i.val = j.val + 1 then nBar
  else nHat ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (by omega) i.isLt⟩

private lemma insertWidth_of_le (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    {k : Fin (m_L + 1)} (hk : k ≤ j.castSucc) : insertWidth nHat j nBar k.castSucc = nHat k := by
  have hle : k.val ≤ j.val := hk; simp [insertWidth, hle]

private lemma insertWidth_inserted (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ) :
    insertWidth nHat j nBar j.castSucc.succ = nBar := by
  simp [insertWidth, show ¬ (j.val + 1 ≤ j.val) by omega]

private lemma insertWidth_of_gt (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    {k : Fin (m_L + 1)} (hk : j.succ ≤ k) : insertWidth nHat j nBar k.succ = nHat k := by
  have hjk : j.val + 1 ≤ k.val := hk
  simp [insertWidth, show ¬ (k.val + 1 ≤ j.val) by omega, show k.val ≠ j.val by omega]

private lemma insertWidth_succAbove (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    (k : Fin (m_L + 1)) : insertWidth nHat j nBar (j.castSucc.succ.succAbove k) = nHat k := by
  by_cases hk : k.castSucc < j.castSucc.succ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
    exact insertWidth_of_le nHat j nBar (Nat.le_of_lt_succ hk)
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hk)]
    exact insertWidth_of_gt nHat j nBar (not_lt.mp hk)

private lemma insertWidth_last (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ) :
    insertWidth nHat j nBar (Fin.last (m_L + 1)) = nHat (Fin.last m_L) :=
  @insertWidth_of_gt m_L nHat j nBar (Fin.last m_L)
    (by have := j.isLt; simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_last]; omega)

private lemma castSucc_succAbove_eq (j r : Fin m_L) (hr : r ≠ j) :
    (j.castSucc.succAbove r).castSucc = j.castSucc.succ.succAbove r.castSucc := by
  have hne : r.val ≠ j.val := fun h ↦ hr (Fin.ext h)
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private lemma succ_succAbove_eq (j r : Fin m_L) (hr : r ≠ j) :
    (j.castSucc.succAbove r).succ = j.castSucc.succ.succAbove r.succ := by
  have hne : r.val ≠ j.val := fun h ↦ hr (Fin.ext h)
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private lemma evalChainPrefix_congr_idx (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (x : Fin (nHat 0) → ℝ) {k₁ k₂ : Fin (m_L + 1)} (hk : k₁ = k₂)
    (i : Fin (nHat k₁)) : evalChainPrefix nHat σ θ x k₁ i =
      evalChainPrefix nHat σ θ x k₂ (Fin.cast (congrArg nHat hk) i) := by subst hk; rfl

private def insertParams (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    (p₀ : Matrix (Fin nBar) (Fin (nHat j.castSucc)) ℝ × (Fin nBar → ℝ))
    (p₁ : Matrix (Fin (nHat j.succ)) (Fin nBar) ℝ × (Fin (nHat j.succ) → ℝ))
    (θ : ChainParams nHat) : ChainParams (insertWidth nHat j nBar) :=
  Fin.insertNth
    (α := fun s ↦ Matrix (Fin (insertWidth nHat j nBar s.succ))
      (Fin (insertWidth nHat j nBar s.castSucc)) ℝ × (Fin (insertWidth nHat j nBar s.succ) → ℝ))
    j.castSucc
    (reindexLayerParam (insertWidth_of_le nHat j nBar le_rfl) (insertWidth_inserted nHat j nBar) p₀)
    (fun r ↦ if hr : r = j then
      reindexLayerParam
        (by subst hr; rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
            exact insertWidth_inserted nHat r nBar)
        (by subst hr; rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]
            exact insertWidth_of_gt nHat r nBar le_rfl) p₁
    else
      reindexLayerParam
        (by rw [castSucc_succAbove_eq j r hr]; exact insertWidth_succAbove nHat j nBar r.castSucc)
        (by rw [succ_succAbove_eq j r hr]; exact insertWidth_succAbove nHat j nBar r.succ) (θ r))

private lemma insertParams_castSucc_self (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (nBar : ℕ)
    (p₀ : Matrix (Fin nBar) (Fin (nHat j.castSucc)) ℝ × (Fin nBar → ℝ))
    (p₁ : Matrix (Fin (nHat j.succ)) (Fin nBar) ℝ × (Fin (nHat j.succ) → ℝ))
    (θ : ChainParams nHat) : insertParams nHat j nBar p₀ p₁ θ j.castSucc =
      reindexLayerParam (insertWidth_of_le nHat j nBar le_rfl)
        (insertWidth_inserted nHat j nBar) p₀ := Fin.insertNth_apply_same ..

private lemma evalChainPrefix_insert_of_split (nHat : Fin (m_L + 1) → ℕ)
    (σ : Fin m_L → ℝ → ℝ) (θ : ChainParams nHat) (j : Fin m_L) (nBar : ℕ) (σ₀ : ℝ → ℝ)
    (p₀ : Matrix (Fin nBar) (Fin (nHat j.castSucc)) ℝ × (Fin nBar → ℝ))
    (p₁ : Matrix (Fin (nHat j.succ)) (Fin nBar) ℝ × (Fin (nHat j.succ) → ℝ)) (x : Fin (nHat 0) → ℝ)
    (hsplit : layerOp (σ j) (θ j).1 (θ j).2 (evalChainPrefix nHat σ θ x j.castSucc) =
      layerOp (σ j) p₁.1 p₁.2 (layerOp σ₀ p₀.1 p₀.2 (evalChainPrefix nHat σ θ x j.castSucc))) :
    ∀ (k : Fin (m_L + 1)) (i : Fin (insertWidth nHat j nBar (j.castSucc.succ.succAbove k))),
      evalChainPrefix (insertWidth nHat j nBar)
          (Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ)
          (insertParams nHat j nBar p₀ p₁ θ) x (j.castSucc.succ.succAbove k) i =
        evalChainPrefix nHat σ θ x k (Fin.cast (insertWidth_succAbove nHat j nBar k) i) := by
  let w := insertWidth nHat j nBar
  let act := Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ
  let θ' := insertParams nHat j nBar p₀ p₁ θ
  let x₀ : Fin (w 0) → ℝ := x
  intro k; induction k using Fin.induction with
  | zero =>
    intro i; have h0 : j.castSucc.succ.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (Nat.zero_lt_succ j.val)
    change evalChainPrefix w act θ' x₀ (j.castSucc.succ.succAbove 0) i = _
    rw [evalChainPrefix_congr_idx w act θ' x₀ h0, evalChainPrefix_zero, evalChainPrefix_zero]
    exact congrArg x (Fin.ext rfl)
  | succ r ih =>
    intro i; change evalChainPrefix w act θ' x₀ (j.castSucc.succ.succAbove r.succ) i = _
    by_cases hr : r = j
    · cases hr
      let s := j.castSucc.succAbove j
      have hs_self : s = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
      have hs_c : s.castSucc = j.castSucc.succ := congrArg Fin.castSucc hs_self
      have hsub0 : j.castSucc.succ.succAbove j.castSucc = j.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_succ_self j.val)
      have hsub1 : j.castSucc.succ.succAbove j.succ = s.succ :=
        (Fin.succAbove_of_le_castSucc _ _ le_rfl).trans (congrArg Fin.succ hs_self.symm)
      have hprev0 : ∀ u : Fin (w j.castSucc.castSucc),
          evalChainPrefix w act θ' x₀ j.castSucc.castSucc u =
            evalChainPrefix nHat σ θ x j.castSucc
              (Fin.cast (insertWidth_of_le nHat j nBar le_rfl) u) := fun u ↦ by
        have hu := ih (Fin.cast (congrArg w hsub0.symm) u)
        change evalChainPrefix w act θ' x₀ (j.castSucc.succ.succAbove j.castSucc) _ = _ at hu
        rw [evalChainPrefix_congr_idx w act θ' x₀ hsub0] at hu
        exact (congrArg (evalChainPrefix w act θ' x₀ j.castSucc.castSucc) (Fin.ext rfl)).trans
          (hu.trans (congrArg (evalChainPrefix nHat σ θ x j.castSucc) (Fin.ext rfl)))
      have hmid : ∀ v : Fin (w s.castSucc),
          evalChainPrefix w act θ' x₀ s.castSucc v =
            layerOp σ₀ p₀.1 p₀.2 (evalChainPrefix nHat σ θ x j.castSucc)
              (Fin.cast (by rw [hs_c]; exact insertWidth_inserted nHat j nBar) v) := fun v ↦ by
        rw [evalChainPrefix_congr_idx w act θ' x₀ hs_c, evalChainPrefix_succ,
          show act j.castSucc = σ₀ from Fin.insertNth_apply_same ..,
          show θ' j.castSucc = _ from insertParams_castSucc_self nHat j nBar p₀ p₁ θ]
        exact (layerOp_reindexLayerParam _ _ σ₀ p₀ hprev0 (Fin.cast (congrArg w hs_c) v)).trans
          (congrArg (layerOp σ₀ p₀.1 p₀.2 (evalChainPrefix nHat σ θ x j.castSucc)) (Fin.ext rfl))
      rw [evalChainPrefix_congr_idx w act θ' x₀ hsub1, evalChainPrefix_succ]
      have hparam1 : θ' s = reindexLayerParam
          (by rw [hs_self]; exact insertWidth_inserted nHat j nBar)
          (by rw [hs_self]; exact insertWidth_of_gt nHat j nBar le_rfl) p₁ := by
        dsimp only [s, θ', insertParams]; rw [Fin.insertNth_apply_succAbove]; simp
      rw [show act s = σ j from Fin.insertNth_apply_succAbove .., hparam1]
      have hstep := layerOp_reindexLayerParam
        (by rw [hs_self]; exact insertWidth_inserted nHat j nBar)
        (by rw [hs_self]; exact insertWidth_of_gt nHat j nBar le_rfl) (σ j) p₁
        (fun v ↦ hmid v) (Fin.cast (congrArg w hsub1) i)
      rw [hstep, evalChainPrefix_succ, hsplit]
      exact congrArg
        (layerOp (σ j) p₁.1 p₁.2 (layerOp σ₀ p₀.1 p₀.2 (evalChainPrefix nHat σ θ x j.castSucc)))
        (Fin.ext rfl)
    · have hsub_s : j.castSucc.succ.succAbove r.succ = (j.castSucc.succAbove r).succ :=
        (succ_succAbove_eq j r hr).symm
      have hsub_c : (j.castSucc.succAbove r).castSucc = j.castSucc.succ.succAbove r.castSucc :=
        castSucc_succAbove_eq j r hr
      rw [evalChainPrefix_congr_idx w act θ' x₀ hsub_s, evalChainPrefix_succ, evalChainPrefix_succ]
      have hparam : θ' (j.castSucc.succAbove r) = reindexLayerParam
          (by rw [hsub_c]; exact insertWidth_succAbove nHat j nBar r.castSucc)
          (by rw [← hsub_s]; exact insertWidth_succAbove nHat j nBar r.succ) (θ r) := by
        dsimp only [θ', insertParams]; rw [Fin.insertNth_apply_succAbove]; simp [hr]
      have hprev : ∀ u : Fin (w (j.castSucc.succAbove r).castSucc),
          evalChainPrefix w act θ' x₀ (j.castSucc.succAbove r).castSucc u =
            evalChainPrefix nHat σ θ x r.castSucc
              (Fin.cast (by
                rw [hsub_c]; exact insertWidth_succAbove nHat j nBar r.castSucc) u) := fun u ↦ by
        rw [evalChainPrefix_congr_idx w act θ' x₀ hsub_c]
        have hu := ih (Fin.cast (congrArg w hsub_c) u)
        change evalChainPrefix w act θ' x₀ (j.castSucc.succ.succAbove r.castSucc) _ = _ at hu
        exact hu.trans (congrArg (evalChainPrefix nHat σ θ x r.castSucc) (Fin.ext rfl))
      rw [show act (j.castSucc.succAbove r) = σ r from Fin.insertNth_apply_succAbove .., hparam]
      exact (layerOp_reindexLayerParam _ _ (σ r) (θ r) hprev
        (Fin.cast (congrArg w hsub_s) i)).trans
        (congrArg (layerOp (σ r) (θ r).1 (θ r).2 (evalChainPrefix nHat σ θ x r.castSucc))
          (Fin.ext rfl))

private lemma evalChain_insert_of_split (nHat : Fin (m_L + 1) → ℕ)
    (σ : Fin m_L → ℝ → ℝ) (θ : ChainParams nHat) (j : Fin m_L) (nBar : ℕ) (σ₀ : ℝ → ℝ)
    (p₀ : Matrix (Fin nBar) (Fin (nHat j.castSucc)) ℝ × (Fin nBar → ℝ))
    (p₁ : Matrix (Fin (nHat j.succ)) (Fin nBar) ℝ × (Fin (nHat j.succ) → ℝ)) (x : Fin (nHat 0) → ℝ)
    (hsplit : layerOp (σ j) (θ j).1 (θ j).2 (evalChainPrefix nHat σ θ x j.castSucc) =
      layerOp (σ j) p₁.1 p₁.2 (layerOp σ₀ p₀.1 p₀.2 (evalChainPrefix nHat σ θ x j.castSucc))) :
    evalChain (insertWidth nHat j nBar) (Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ)
        (insertParams nHat j nBar p₀ p₁ θ) x ∘ Fin.cast (insertWidth_last nHat j nBar).symm =
      evalChain nHat σ θ x := by
  let w := insertWidth nHat j nBar
  let act := Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ
  let θ' := insertParams nHat j nBar p₀ p₁ θ
  let x₀ : Fin (w 0) → ℝ := x
  funext r; change evalChain w act θ' x₀ (Fin.cast (insertWidth_last nHat j nBar).symm r) = _
  rw [← evalChainPrefix_last_eq_evalChain, ← evalChainPrefix_last_eq_evalChain]
  have hlast : j.castSucc.succ.succAbove (Fin.last m_L) = Fin.last (m_L + 1) :=
    Fin.succAbove_of_le_castSucc _ _ (by
      have := j.isLt; simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc,
        Fin.val_last]; omega)
  have h := evalChainPrefix_insert_of_split nHat σ θ j nBar σ₀ p₀ p₁ x hsplit (Fin.last m_L)
    (Fin.cast (insertWidth_succAbove nHat j nBar (Fin.last m_L)).symm r)
  change evalChainPrefix w act θ' x₀ (j.castSucc.succ.succAbove (Fin.last m_L)) _ = _ at h
  rw [evalChainPrefix_congr_idx w act θ' x₀ hlast] at h
  exact (congrArg (evalChainPrefix w act θ' x₀ (Fin.last (m_L + 1))) (Fin.ext rfl)).trans
    (h.trans (congrArg (evalChainPrefix nHat σ θ x (Fin.last m_L)) (Fin.ext rfl)))

private lemma mlpspec_insert_layerActivation (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (w : Fin (m_L + 2) → ℕ) (σ₀ : ℝ → ℝ) :
    ({ width := w
       activation := fun r ↦
         Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ spec.layerActivation r.castSucc } :
        TauCeti.Neuromanifold.MLPSpec ℝ (m_L + 1)).layerActivation =
      Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ spec.layerActivation := by
  funext s; cases s using Fin.lastCases with
  | last =>
    rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_last]
    let jLast : Fin m_L := ⟨m_L - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) zero_lt_one⟩
    have hj_lt := j.isLt
    have hle : j.castSucc ≤ jLast.castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, jLast]; omega
    have hsub : j.castSucc.succAbove jLast = Fin.last m_L := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle]; exact Fin.ext (by simp [jLast]; omega)
    rw [← hsub, Fin.insertNth_apply_succAbove]
    exact (spec.layerActivation_of_val_add_one_eq jLast (by simp [jLast]; omega)).symm
  | cast r => exact TauCeti.Neuromanifold.MLPSpec.layerActivation_castSucc _ r

end InsertCommon

/-! ### Inserting a New Layer — Option 1 (Pre-Insertion) -/

section InsertLayerPre

variable {m_L m_T B : ℕ}

/-- Layer width tuple of depth `m_L + 1` obtained by inserting a new hidden layer of width
`B * nHat j.castSucc` at index `j.castSucc.succ` (between `j.castSucc` and `j.succ`), keeping
earlier widths unchanged and shifting subsequent widths up by `1`. -/
@[expose]
def insertLayerPreWidth (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    (i : Fin (m_L + 2)) : ℕ :=
  if hi : i.val ≤ j.val then nHat ⟨i.val, Nat.lt_succ_of_le (hi.trans (Nat.le_of_lt j.isLt))⟩
  else if i.val = j.val + 1 then B * nHat j.castSucc
  else nHat ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (by omega) i.isLt⟩

theorem insertLayerPreWidth_def (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    (i : Fin (m_L + 2)) :
    insertLayerPreWidth nHat j B i =
      if hi : i.val ≤ j.val then nHat ⟨i.val, Nat.lt_succ_of_le (hi.trans (Nat.le_of_lt j.isLt))⟩
      else if i.val = j.val + 1 then B * nHat j.castSucc
      else nHat ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (by omega) i.isLt⟩ := rfl

/-- Input width `0` is definitionally preserved by `insertLayerPreWidth`. -/
theorem insertLayerPreWidth_zero (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ) :
    insertLayerPreWidth nHat j B 0 = nHat 0 := rfl

@[simp, grind =] theorem insertLayerPreWidth_of_le (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    {k : Fin (m_L + 1)} (hk : k ≤ j.castSucc) : insertLayerPreWidth nHat j B k.castSucc = nHat k :=
  insertWidth_of_le nHat j (B * nHat j.castSucc) hk

@[simp, grind =] theorem insertLayerPreWidth_inserted (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) : insertLayerPreWidth nHat j B j.castSucc.succ = B * nHat j.castSucc :=
  insertWidth_inserted nHat j (B * nHat j.castSucc)

@[simp, grind =] theorem insertLayerPreWidth_of_gt (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    {k : Fin (m_L + 1)} (hk : j.succ ≤ k) : insertLayerPreWidth nHat j B k.succ = nHat k :=
  insertWidth_of_gt nHat j (B * nHat j.castSucc) hk

@[simp, grind =] theorem insertLayerPreWidth_last (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) : insertLayerPreWidth nHat j B (Fin.last (m_L + 1)) = nHat (Fin.last m_L) :=
  insertWidth_last nHat j (B * nHat j.castSucc)

/-- Layerwise activation tuple of depth `m_L + 1` obtained by inserting activation `σ₀` at index
`j.castSucc`, keeping `σ j` at `j.succ`, and shifting subsequent activations up by `1`. -/
def insertLayerPreAct (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ) : Fin (m_L + 1) → ℝ → ℝ :=
  Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ

theorem insertLayerPreAct_def (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ) :
    insertLayerPreAct σ j σ₀ = Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ := by rfl

@[simp, grind =] theorem insertLayerPreAct_castSucc_self (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L)
    (σ₀ : ℝ → ℝ) : insertLayerPreAct σ j σ₀ j.castSucc = σ₀ := Fin.insertNth_apply_same ..

@[simp, grind =] theorem insertLayerPreAct_succ_self (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L)
    (σ₀ : ℝ → ℝ) : insertLayerPreAct σ j σ₀ j.succ = σ j := by
  rw [insertLayerPreAct_def, ← Fin.succAbove_of_le_castSucc j.castSucc j le_rfl,
    Fin.insertNth_apply_succAbove]

@[simp, grind =] theorem insertLayerPreAct_of_lt (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ)
    {r : Fin m_L} (hr : r < j) : insertLayerPreAct σ j σ₀ r.castSucc = σ r := by
  rw [insertLayerPreAct_def, ← Fin.succAbove_of_castSucc_lt j.castSucc r hr,
    Fin.insertNth_apply_succAbove]

@[simp, grind =] theorem insertLayerPreAct_of_le (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ)
    {r : Fin m_L} (hr : j ≤ r) : insertLayerPreAct σ j σ₀ r.succ = σ r := by
  rw [insertLayerPreAct_def, ← Fin.succAbove_of_le_castSucc j.castSucc r hr,
    Fin.insertNth_apply_succAbove]

/-- Parameter family for `insertLayerPreWidth nHat j B`: replaces layer `j` by
`(insertPreWeight0 (nHat j.castSucc) B β, insertPreBias0 (nHat j.castSucc) B μ)` followed by
`(insertPreWeight1 B β (θ j).1, (θ j).2)` and preserves all other layers. -/
noncomputable def insertLayerPreParams (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ) (μ β : ℝ)
    (θ : ChainParams nHat) : ChainParams (insertLayerPreWidth nHat j B) :=
  insertParams nHat j (B * nHat j.castSucc)
    (insertPreWeight0 (nHat j.castSucc) B β, insertPreBias0 (nHat j.castSucc) B μ)
    (insertPreWeight1 B β (θ j).1, (θ j).2) θ

@[simp, grind =] theorem insertLayerPreParams_fst_castSucc_apply (nHat : Fin (m_L + 1) → ℕ)
    (j : Fin m_L) (B : ℕ) (μ β : ℝ) (θ : ChainParams nHat)
    (u : Fin (insertLayerPreWidth nHat j B j.castSucc.succ))
    (v : Fin (insertLayerPreWidth nHat j B j.castSucc.castSucc)) :
    (insertLayerPreParams nHat j B μ β θ j.castSucc).1 u v =
      insertPreWeight0 (nHat j.castSucc) B β (Fin.cast (insertLayerPreWidth_inserted nHat j B) u)
        (Fin.cast (insertLayerPreWidth_of_le nHat j B le_rfl) v) := by
  change ((insertParams nHat j _ _ _ θ) j.castSucc).1 u v = _; rw [insertParams_castSucc_self]; rfl

@[simp, grind =] theorem insertLayerPreParams_snd_castSucc_apply (nHat : Fin (m_L + 1) → ℕ)
    (j : Fin m_L) (B : ℕ) (μ β : ℝ) (θ : ChainParams nHat)
    (u : Fin (insertLayerPreWidth nHat j B j.castSucc.succ)) :
    (insertLayerPreParams nHat j B μ β θ j.castSucc).2 u =
      insertPreBias0 (nHat j.castSucc) B μ
        (Fin.cast (insertLayerPreWidth_inserted nHat j B) u) := by
  change ((insertParams nHat j _ _ _ θ) j.castSucc).2 u = _; rw [insertParams_castSucc_self]; rfl

/-- Pre-inserting a new hidden layer at `j` with `0 < β` and `SumsIdentityWith σ₀ I B μ` preserves
`evalChain` identically on any input `x` whose prefix at `j.castSucc` lies in `insertPreDomain`. -/
theorem evalChain_insertLayerPre_of_mem (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ) {x : Fin (nHat 0) → ℝ}
    (hx : evalChainPrefix nHat σ θ x j.castSucc ∈ insertPreDomain (nHat j.castSucc) β I) :
    evalChain (insertLayerPreWidth nHat j B) (insertLayerPreAct σ j σ₀)
        (insertLayerPreParams nHat j B μ β θ) x ∘
        Fin.cast (insertLayerPreWidth_last nHat j B).symm = evalChain nHat σ θ x :=
  evalChain_insert_of_split nHat σ θ j (B * nHat j.castSucc) σ₀ _ _ x
    (layerOp_eq_comp_insertPre (σ := σ j) hβ hσ₀ (θ j).1 (θ j).2 hx)

/-- Scaling parameter `β` for pre-insertion at layer `j` computed by forward-propagating training
inputs `y` up to layer `j.castSucc` and applying `chooseBetaPre δ`. -/
noncomputable def insertLayerPreBeta (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) (y : Fin m_T → Fin (nHat 0) → ℝ) : ℝ :=
  chooseBetaPre δ (fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc)

theorem insertLayerPreBeta_def (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) (y : Fin m_T → Fin (nHat 0) → ℝ) :
    insertLayerPreBeta nHat σ θ j δ y =
      chooseBetaPre δ (fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc) := by rfl

/-- `insertLayerPreBeta` is strictly positive whenever `0 < δ`. -/
theorem insertLayerPreBeta_pos (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {δ : ℝ} (hδ : 0 < δ)
    (y : Fin m_T → Fin (nHat 0) → ℝ) : 0 < insertLayerPreBeta nHat σ θ j δ y :=
  chooseBetaPre_pos hδ _

/-- Whenever at least one forward-propagated training coordinate at `j.castSucc` is nonzero,
`insertLayerPreBeta` equals `δ / (2 * ‖fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc‖)`. -/
theorem insertLayerPreBeta_eq_div_norm (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) {y : Fin m_T → Fin (nHat 0) → ℝ}
    (hy : ∃ (k : Fin m_T) (i : Fin (nHat j.castSucc)),
      evalChainPrefix nHat σ θ (y k) j.castSucc i ≠ 0) :
    insertLayerPreBeta nHat σ θ j δ y =
      δ / (2 * ‖fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc‖) := by
  obtain ⟨k, i, hne⟩ := hy
  exact chooseBetaPre_eq_div_norm δ (norm_pos_iff.mpr fun h0 ↦ hne (congrFun (congrFun h0 k) i))

/-- Whenever at least one forward-propagated training coordinate at `j.castSucc` is nonzero,
`insertLayerPreBeta` equals `δ / (2 * sSup {|evalChainPrefix nHat σ θ (y k) j.castSucc i|})`. -/
theorem insertLayerPreBeta_eq_div_sSup (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) {y : Fin m_T → Fin (nHat 0) → ℝ}
    (hy : ∃ (k : Fin m_T) (i : Fin (nHat j.castSucc)),
      evalChainPrefix nHat σ θ (y k) j.castSucc i ≠ 0) :
    insertLayerPreBeta nHat σ θ j δ y =
      δ / (2 * sSup {r : ℝ | ∃ k : Fin m_T, ∃ i : Fin (nHat j.castSucc),
        r = |evalChainPrefix nHat σ θ (y k) j.castSucc i|}) := by
  obtain ⟨k, i, hne⟩ := hy
  exact chooseBetaPre_eq_div_sSup δ (norm_pos_iff.mpr fun h0 ↦ hne (congrFun (congrFun h0 k) i))

/-- Training-set preservation for pre-insertion: for `0 < δ` with `Set.Ioo (-δ) δ ⊆ I` and
`SumsIdentityWith σ₀ I B μ`, setting `β = insertLayerPreBeta nHat σ θ j δ y` preserves network
outputs on every training input `y k`, and on an open neighborhood `U` of `Set.range y` when all
preceding activations `σ r` (`r < j`) are continuous. -/
theorem evalChain_insertLayerPre_training (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (y : Fin m_T → Fin (nHat 0) → ℝ) :
    let β := insertLayerPreBeta nHat σ θ j δ y
    (∀ k : Fin m_T,
      evalChain (insertLayerPreWidth nHat j B) (insertLayerPreAct σ j σ₀)
        (insertLayerPreParams nHat j B μ β θ) (y k) ∘
          Fin.cast (insertLayerPreWidth_last nHat j B).symm = evalChain nHat σ θ (y k)) ∧
    ((∀ r : Fin m_L, r < j → Continuous (σ r)) →
      ∃ U : Set (Fin (nHat 0) → ℝ), IsOpen U ∧ Set.range y ⊆ U ∧ ∀ x ∈ U,
        evalChain (insertLayerPreWidth nHat j B) (insertLayerPreAct σ j σ₀)
          (insertLayerPreParams nHat j B μ β θ) x ∘
            Fin.cast (insertLayerPreWidth_last nHat j B).symm = evalChain nHat σ θ x) := by
  set z := fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc
  have hβ := insertLayerPreBeta_pos nHat σ θ j hδ y
  refine ⟨fun k ↦ evalChain_insertLayerPre_of_mem nHat σ θ j hβ hσ₀
    (chooseBetaPre_mem_insertPreDomain hδ hI z k), fun hcont ↦ ?_⟩
  obtain ⟨U₀, hU₀_open, hU₀_range, hU₀_sub⟩ := exists_isOpen_range_subset_insertPreDomain hδ hI z
  have hpref_cont := continuous_evalChainPrefix nHat σ θ j.castSucc fun r hr ↦
    hcont r (Fin.castSucc_lt_castSucc_iff.mp hr)
  exact ⟨(fun x ↦ evalChainPrefix nHat σ θ x j.castSucc) ⁻¹' U₀, hU₀_open.preimage hpref_cont,
    fun _ ⟨k, hk⟩ ↦ hk ▸ hU₀_range ⟨k, rfl⟩,
    fun x hx ↦ evalChain_insertLayerPre_of_mem nHat σ θ j hβ hσ₀ (hU₀_sub hx)⟩

/-- Multilayer perceptron specification of depth `m_L + 1` obtained from `spec : MLPSpec ℝ m_L` by
pre-inserting a new hidden layer of width `B * spec.width j.castSucc` with activation `σ₀`. -/
@[expose] def insertLayerPreSpec (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L) (j : Fin m_L)
    (B : ℕ) (σ₀ : ℝ → ℝ) : TauCeti.Neuromanifold.MLPSpec ℝ (m_L + 1) where
  width := insertLayerPreWidth spec.width j B
  activation r := insertLayerPreAct spec.layerActivation j σ₀ r.castSucc

@[simp, grind =] theorem insertLayerPreSpec_width (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (B : ℕ) (σ₀ : ℝ → ℝ) :
    (insertLayerPreSpec spec j B σ₀).width = insertLayerPreWidth spec.width j B := rfl

@[simp, grind =] theorem insertLayerPreSpec_layerActivation
    (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L) (j : Fin m_L) (B : ℕ) (σ₀ : ℝ → ℝ) :
    (insertLayerPreSpec spec j B σ₀).layerActivation =
      insertLayerPreAct spec.layerActivation j σ₀ :=
  mlpspec_insert_layerActivation spec j (insertLayerPreWidth spec.width j B) σ₀

/-- Specialization of pre-insertion to `TauCeti.Neuromanifold.MLPSpec.realize`: whenever `0 < β`,
`SumsIdentityWith σ₀ I B μ`, and `spec.evalPrefix θ x j.castSucc` lies in `insertPreDomain`,
`insertLayerPreSpec spec j B σ₀` realizes the exact same output at `x` as `spec`. -/
theorem mlpspec_realize_insertLayerPre (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (θ : spec.Parameters) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ) {x : Fin (spec.width 0) → ℝ}
    (hx : spec.evalPrefix θ x j.castSucc ∈ insertPreDomain (spec.width j.castSucc) β I) :
    (insertLayerPreSpec spec j B σ₀).realize
        (insertLayerPreParams spec.width j B μ β θ) x ∘
        Fin.cast (insertLayerPreWidth_last spec.width j B).symm = spec.realize θ x := by
  rw [mlpspec_evalPrefix_eq_evalChainPrefix] at hx
  let spec' := insertLayerPreSpec spec j B σ₀
  let θ' : spec'.Parameters := insertLayerPreParams spec.width j B μ β θ
  let x' : Fin (spec'.width 0) → ℝ := x
  change spec'.realize θ' x' ∘ Fin.cast (insertLayerPreWidth_last spec.width j B).symm =
    spec.realize θ x
  rw [mlpspec_realize_eq_evalChain spec' θ', mlpspec_realize_eq_evalChain spec θ,
    insertLayerPreSpec_layerActivation]
  exact evalChain_insertLayerPre_of_mem spec.width spec.layerActivation θ j hβ hσ₀ hx

end InsertLayerPre

/-! ### Inserting a New Layer — Option 2 (Post-Insertion) -/

section InsertLayerPost

variable {m_L m_T B : ℕ}

/-- Layer width tuple of depth `m_L + 1` obtained by inserting a new hidden layer of width
`B * nHat j.succ` at index `j.castSucc.succ`, keeping earlier widths and shifting higher widths. -/
@[expose] def insertLayerPostWidth (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    (i : Fin (m_L + 2)) : ℕ :=
  if hi : i.val ≤ j.val then nHat ⟨i.val, Nat.lt_succ_of_le (hi.trans (Nat.le_of_lt j.isLt))⟩
  else if i.val = j.val + 1 then B * nHat j.succ
  else nHat ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (by omega) i.isLt⟩

theorem insertLayerPostWidth_def (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ)
    (i : Fin (m_L + 2)) :
    insertLayerPostWidth nHat j B i =
      if hi : i.val ≤ j.val then nHat ⟨i.val, Nat.lt_succ_of_le (hi.trans (Nat.le_of_lt j.isLt))⟩
      else if i.val = j.val + 1 then B * nHat j.succ
      else nHat ⟨i.val - 1, Nat.sub_lt_right_of_lt_add (by omega) i.isLt⟩ := rfl

/-- Input width `0` is definitionally preserved by `insertLayerPostWidth`. -/
theorem insertLayerPostWidth_zero (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ) :
    insertLayerPostWidth nHat j B 0 = nHat 0 := rfl

@[simp, grind =] theorem insertLayerPostWidth_of_le (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) {k : Fin (m_L + 1)} (hk : k ≤ j.castSucc) :
    insertLayerPostWidth nHat j B k.castSucc = nHat k :=
  insertWidth_of_le nHat j (B * nHat j.succ) hk

@[simp, grind =] theorem insertLayerPostWidth_inserted (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) : insertLayerPostWidth nHat j B j.castSucc.succ = B * nHat j.succ :=
  insertWidth_inserted nHat j (B * nHat j.succ)

@[simp, grind =] theorem insertLayerPostWidth_of_gt (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) {k : Fin (m_L + 1)} (hk : j.succ ≤ k) :
    insertLayerPostWidth nHat j B k.succ = nHat k :=
  insertWidth_of_gt nHat j (B * nHat j.succ) hk

@[simp, grind =] theorem insertLayerPostWidth_last (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L)
    (B : ℕ) : insertLayerPostWidth nHat j B (Fin.last (m_L + 1)) = nHat (Fin.last m_L) :=
  insertWidth_last nHat j (B * nHat j.succ)

/-- Layerwise activation tuple of depth `m_L + 1` obtained by post-inserting activation `σ₀` at
index `j.castSucc`, keeping `σ j` at `j.succ`, and shifting subsequent activations up by `1`. -/
def insertLayerPostAct (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ) : Fin (m_L + 1) → ℝ → ℝ :=
  Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ

theorem insertLayerPostAct_def (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ) :
    insertLayerPostAct σ j σ₀ = Fin.insertNth (α := fun _ ↦ ℝ → ℝ) j.castSucc σ₀ σ := by rfl

@[simp, grind =] theorem insertLayerPostAct_castSucc_self (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L)
    (σ₀ : ℝ → ℝ) : insertLayerPostAct σ j σ₀ j.castSucc = σ₀ := Fin.insertNth_apply_same ..

@[simp, grind =] theorem insertLayerPostAct_succ_self (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L)
    (σ₀ : ℝ → ℝ) : insertLayerPostAct σ j σ₀ j.succ = σ j := by
  rw [insertLayerPostAct_def, ← Fin.succAbove_of_le_castSucc j.castSucc j le_rfl,
    Fin.insertNth_apply_succAbove]

@[simp, grind =] theorem insertLayerPostAct_of_lt (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ)
    {r : Fin m_L} (hr : r < j) : insertLayerPostAct σ j σ₀ r.castSucc = σ r := by
  rw [insertLayerPostAct_def, ← Fin.succAbove_of_castSucc_lt j.castSucc r hr,
    Fin.insertNth_apply_succAbove]

@[simp, grind =] theorem insertLayerPostAct_of_le (σ : Fin m_L → ℝ → ℝ) (j : Fin m_L) (σ₀ : ℝ → ℝ)
    {r : Fin m_L} (hr : j ≤ r) : insertLayerPostAct σ j σ₀ r.succ = σ r := by
  rw [insertLayerPostAct_def, ← Fin.succAbove_of_le_castSucc j.castSucc r hr,
    Fin.insertNth_apply_succAbove]

/-- Parameter family for `insertLayerPostWidth nHat j B`: replaces layer `j` by
`(insertPostWeight0 B β (θ j).1, insertPostBias0 B β μ (θ j).2)` followed by
`(insertPostWeight1 (nHat j.succ) B β, 0)` and preserves all other layers. -/
noncomputable def insertLayerPostParams (nHat : Fin (m_L + 1) → ℕ) (j : Fin m_L) (B : ℕ) (μ β : ℝ)
    (θ : ChainParams nHat) : ChainParams (insertLayerPostWidth nHat j B) :=
  insertParams nHat j (B * nHat j.succ)
    (insertPostWeight0 B β (θ j).1, insertPostBias0 B β μ (θ j).2)
    (insertPostWeight1 (nHat j.succ) B β, 0) θ

@[simp, grind =] theorem insertLayerPostParams_fst_castSucc_apply (nHat : Fin (m_L + 1) → ℕ)
    (j : Fin m_L) (B : ℕ) (μ β : ℝ) (θ : ChainParams nHat)
    (u : Fin (insertLayerPostWidth nHat j B j.castSucc.succ))
    (v : Fin (insertLayerPostWidth nHat j B j.castSucc.castSucc)) :
    (insertLayerPostParams nHat j B μ β θ j.castSucc).1 u v =
      insertPostWeight0 B β (θ j).1 (Fin.cast (insertLayerPostWidth_inserted nHat j B) u)
        (Fin.cast (insertLayerPostWidth_of_le nHat j B le_rfl) v) := by
  change ((insertParams nHat j _ _ _ θ) j.castSucc).1 u v = _; rw [insertParams_castSucc_self]; rfl

@[simp, grind =] theorem insertLayerPostParams_snd_castSucc_apply (nHat : Fin (m_L + 1) → ℕ)
    (j : Fin m_L) (B : ℕ) (μ β : ℝ) (θ : ChainParams nHat)
    (u : Fin (insertLayerPostWidth nHat j B j.castSucc.succ)) :
    (insertLayerPostParams nHat j B μ β θ j.castSucc).2 u =
      insertPostBias0 B β μ (θ j).2
        (Fin.cast (insertLayerPostWidth_inserted nHat j B) u) := by
  change ((insertParams nHat j _ _ _ θ) j.castSucc).2 u = _; rw [insertParams_castSucc_self]; rfl

/-- Post-inserting a new hidden layer at `j` with `0 < β` and `SumsIdentityWith σ₀ I B μ` preserves
`evalChain` identically on any input `x` whose prefix at `j.castSucc` lies in `insertPostDomain`. -/
theorem evalChain_insertLayerPost_of_mem (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ) {x : Fin (nHat 0) → ℝ}
    (hx : evalChainPrefix nHat σ θ x j.castSucc ∈ insertPostDomain (θ j).1 (θ j).2 β I) :
    evalChain (insertLayerPostWidth nHat j B) (insertLayerPostAct σ j σ₀)
        (insertLayerPostParams nHat j B μ β θ) x ∘
        Fin.cast (insertLayerPostWidth_last nHat j B).symm = evalChain nHat σ θ x :=
  evalChain_insert_of_split nHat σ θ j (B * nHat j.succ) σ₀ _ _ x
    (layerOp_eq_comp_insertPost (σ := σ j) hβ hσ₀ (θ j).1 (θ j).2 hx)

/-- Scaling parameter `β` for post-insertion at layer `j` computed by forward-propagating training
inputs `y` up to layer `j.castSucc` and applying `chooseBetaPost (θ j).1 (θ j).2 δ`. -/
noncomputable def insertLayerPostBeta (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) (y : Fin m_T → Fin (nHat 0) → ℝ) : ℝ :=
  chooseBetaPost (θ j).1 (θ j).2 δ (fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc)

theorem insertLayerPostBeta_def (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) (y : Fin m_T → Fin (nHat 0) → ℝ) :
    insertLayerPostBeta nHat σ θ j δ y =
      chooseBetaPost (θ j).1 (θ j).2 δ (fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc) := by rfl

/-- `insertLayerPostBeta` is strictly positive whenever `0 < δ`. -/
theorem insertLayerPostBeta_pos (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {δ : ℝ} (hδ : 0 < δ)
    (y : Fin m_T → Fin (nHat 0) → ℝ) : 0 < insertLayerPostBeta nHat σ θ j δ y :=
  chooseBetaPost_pos (θ j).1 (θ j).2 hδ _

/-- Whenever at least one affine pre-activation coordinate at layer `j` across the training set is
nonzero, `insertLayerPostBeta` equals
`δ / (2 * ‖fun k ↦ (θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc + (θ j).2‖)`. -/
theorem insertLayerPostBeta_eq_div_norm (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) {y : Fin m_T → Fin (nHat 0) → ℝ}
    (hy : ∃ (k : Fin m_T) (i : Fin (nHat j.succ)),
      ((θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc) i + (θ j).2 i ≠ 0) :
    insertLayerPostBeta nHat σ θ j δ y =
      δ / (2 * ‖fun k ↦ (θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc + (θ j).2‖) := by
  obtain ⟨k, i, hne⟩ := hy
  refine chooseBetaPost_eq_div_norm (θ j).1 (θ j).2 δ (norm_pos_iff.mpr fun h0 ↦ hne ?_)
  simpa only [Pi.add_apply, Pi.zero_apply] using congrFun (congrFun h0 k) i

/-- Whenever at least one affine pre-activation coordinate at layer `j` across the training set is
nonzero, `insertLayerPostBeta` equals
`δ / (2 * sSup {|((θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc) i + (θ j).2 i|})`. -/
theorem insertLayerPostBeta_eq_div_sSup (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) (δ : ℝ) {y : Fin m_T → Fin (nHat 0) → ℝ}
    (hy : ∃ (k : Fin m_T) (i : Fin (nHat j.succ)),
      ((θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc) i + (θ j).2 i ≠ 0) :
    insertLayerPostBeta nHat σ θ j δ y =
      δ / (2 * sSup {r : ℝ | ∃ k : Fin m_T, ∃ i : Fin (nHat j.succ),
        r = |((θ j).1 *ᵥ evalChainPrefix nHat σ θ (y k) j.castSucc) i + (θ j).2 i|}) := by
  obtain ⟨k, i, hne⟩ := hy
  refine chooseBetaPost_eq_div_sSup (θ j).1 (θ j).2 δ (norm_pos_iff.mpr fun h0 ↦ hne ?_)
  simpa only [Pi.add_apply, Pi.zero_apply] using congrFun (congrFun h0 k) i

/-- Training-set preservation for post-insertion: for `0 < δ` with `Set.Ioo (-δ) δ ⊆ I` and
`SumsIdentityWith σ₀ I B μ`, setting `β = insertLayerPostBeta nHat σ θ j δ y` preserves network
outputs on every training input `y k`, and on an open neighborhood `U` of `Set.range y` when all
preceding activations `σ r` (`r < j`) are continuous. -/
theorem evalChain_insertLayerPost_training (nHat : Fin (m_L + 1) → ℕ) (σ : Fin m_L → ℝ → ℝ)
    (θ : ChainParams nHat) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ δ : ℝ}
    (hδ : 0 < δ) (hI : Set.Ioo (-δ) δ ⊆ I) (hσ₀ : SumsIdentityWith σ₀ I B μ)
    (y : Fin m_T → Fin (nHat 0) → ℝ) :
    let β := insertLayerPostBeta nHat σ θ j δ y
    (∀ k : Fin m_T,
      evalChain (insertLayerPostWidth nHat j B) (insertLayerPostAct σ j σ₀)
        (insertLayerPostParams nHat j B μ β θ) (y k) ∘
          Fin.cast (insertLayerPostWidth_last nHat j B).symm = evalChain nHat σ θ (y k)) ∧
    ((∀ r : Fin m_L, r < j → Continuous (σ r)) →
      ∃ U : Set (Fin (nHat 0) → ℝ), IsOpen U ∧ Set.range y ⊆ U ∧ ∀ x ∈ U,
        evalChain (insertLayerPostWidth nHat j B) (insertLayerPostAct σ j σ₀)
          (insertLayerPostParams nHat j B μ β θ) x ∘
            Fin.cast (insertLayerPostWidth_last nHat j B).symm = evalChain nHat σ θ x) := by
  set z := fun k ↦ evalChainPrefix nHat σ θ (y k) j.castSucc
  have hβ := insertLayerPostBeta_pos nHat σ θ j hδ y
  refine ⟨fun k ↦ evalChain_insertLayerPost_of_mem nHat σ θ j hβ hσ₀
    (chooseBetaPost_mem_insertPostDomain (θ j).1 (θ j).2 hδ hI z k), fun hcont ↦ ?_⟩
  obtain ⟨U₀, hU₀_open, hU₀_range, hU₀_sub⟩ :=
    exists_isOpen_range_subset_insertPostDomain (θ j).1 (θ j).2 hδ hI z
  have hpref_cont := continuous_evalChainPrefix nHat σ θ j.castSucc fun r hr ↦
    hcont r (Fin.castSucc_lt_castSucc_iff.mp hr)
  exact ⟨(fun x ↦ evalChainPrefix nHat σ θ x j.castSucc) ⁻¹' U₀, hU₀_open.preimage hpref_cont,
    fun _ ⟨k, hk⟩ ↦ hk ▸ hU₀_range ⟨k, rfl⟩,
    fun x hx ↦ evalChain_insertLayerPost_of_mem nHat σ θ j hβ hσ₀ (hU₀_sub hx)⟩

/-- Multilayer perceptron specification of depth `m_L + 1` obtained from `spec : MLPSpec ℝ m_L` by
post-inserting a new hidden layer of width `B * spec.width j.succ` with activation `σ₀`. -/
@[expose] def insertLayerPostSpec (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L) (j : Fin m_L)
    (B : ℕ) (σ₀ : ℝ → ℝ) : TauCeti.Neuromanifold.MLPSpec ℝ (m_L + 1) where
  width := insertLayerPostWidth spec.width j B
  activation r := insertLayerPostAct spec.layerActivation j σ₀ r.castSucc

@[simp, grind =] theorem insertLayerPostSpec_width (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (j : Fin m_L) (B : ℕ) (σ₀ : ℝ → ℝ) :
    (insertLayerPostSpec spec j B σ₀).width = insertLayerPostWidth spec.width j B := rfl

@[simp, grind =] theorem insertLayerPostSpec_layerActivation
    (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L) (j : Fin m_L) (B : ℕ) (σ₀ : ℝ → ℝ) :
    (insertLayerPostSpec spec j B σ₀).layerActivation =
      insertLayerPostAct spec.layerActivation j σ₀ :=
  mlpspec_insert_layerActivation spec j (insertLayerPostWidth spec.width j B) σ₀

/-- Specialization of post-insertion to `TauCeti.Neuromanifold.MLPSpec.realize`: whenever `0 < β`,
`SumsIdentityWith σ₀ I B μ`, and `spec.evalPrefix θ x j.castSucc` lies in `insertPostDomain`,
`insertLayerPostSpec spec j B σ₀` realizes the exact same output at `x` as `spec`. -/
theorem mlpspec_realize_insertLayerPost (spec : TauCeti.Neuromanifold.MLPSpec ℝ m_L)
    (θ : spec.Parameters) (j : Fin m_L) {σ₀ : ℝ → ℝ} {I : Set ℝ} {μ β : ℝ}
    (hβ : 0 < β) (hσ₀ : SumsIdentityWith σ₀ I B μ) {x : Fin (spec.width 0) → ℝ}
    (hx : spec.evalPrefix θ x j.castSucc ∈ insertPostDomain (θ j).1 (θ j).2 β I) :
    (insertLayerPostSpec spec j B σ₀).realize
        (insertLayerPostParams spec.width j B μ β θ) x ∘
        Fin.cast (insertLayerPostWidth_last spec.width j B).symm = spec.realize θ x := by
  rw [mlpspec_evalPrefix_eq_evalChainPrefix] at hx
  let spec' := insertLayerPostSpec spec j B σ₀
  let θ' : spec'.Parameters := insertLayerPostParams spec.width j B μ β θ
  let x' : Fin (spec'.width 0) → ℝ := x
  change spec'.realize θ' x' ∘ Fin.cast (insertLayerPostWidth_last spec.width j B).symm =
    spec.realize θ x
  rw [mlpspec_realize_eq_evalChain spec' θ', mlpspec_realize_eq_evalChain spec θ,
    insertLayerPostSpec_layerActivation]
  exact evalChain_insertLayerPost_of_mem spec.width spec.layerActivation θ j hβ hσ₀ hx

end InsertLayerPost

end Papers.arxiv_2410_12625
