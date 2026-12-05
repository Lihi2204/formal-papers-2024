module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.AssignmentValuation

/-!
# $M^\natural$-Concavity, Irreducible Representations, and Characterization of Assignment Valuations

Formalizes the structural results linking bivariate multi-unit assignment valuations,
$M^\natural$-concavity, and irreducible bipartite market representations:

- **$M^\natural$-concavity of assignment valuations**: every bivariate multi-unit assignment
  valuation on $T_\Phi$ is $M^\natural$-concave (`AssignmentRep.isMNaturalConcave_valuation`,
  `IsAssignmentValuation.isMNaturalConcave`).
- **Vertex contraction and irreducibility**: `AssignmentRep.IsIrreducible`,
  `AssignmentRep.contract`, and existence of an irreducible representation with the same total
  supply and valuation (`AssignmentRep.exists_irreducible_rep`).
- **Proposition 3.1** (`prop_relation_weight_slope_and_supply`): for an irreducible representation,
  a two-dimensional maximizer set $D_f(p)$ is of zero-type when $p \notin \mathrm{im}(w)$ and of
  positive-type with edge-length difference $\ell_{\mathrm{LH}}(D_f(p)) - \ell_{\mathrm{UH}}(D_f(p))
  = \varphi(i_p)$ when $p = w(i_p)$.
- **Corollary 3.2** (`unique_irreducible_representation`,
  `exists_unique_irreducible_representation`): an irreducible representation of an assignment
  valuation is unique up to agent permutation.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06152

/-! ### Helper Index Embedding for Deleting a Single Agent -/

private def contractEmb {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n) (i : Fin (n - 1)) : Fin n :=
  ((v.cast hn.symm).succAbove i).cast hn

private lemma contractEmb_injective {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n) :
    Function.Injective (contractEmb v hn) := fun i j hij ↦ by
  have hval := congrArg Fin.val hij
  exact Fin.succAbove_right_injective (Fin.ext hval)

private lemma contractEmb_ne {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n) (i : Fin (n - 1)) :
    contractEmb v hn i ≠ v := fun h ↦ by
  have hval := congrArg Fin.val h
  exact Fin.succAbove_ne (v.cast hn.symm) i (Fin.ext hval)

private lemma exists_contractEmb_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v) (hn : n - 1 + 1 = n) :
    ∃ i : Fin (n - 1), contractEmb v hn i = u := by
  have huv' : u.cast hn.symm ≠ v.cast hn.symm := fun h ↦ by
    have hv := congrArg Fin.val h; exact huv (Fin.ext hv)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq huv'
  have hvi := congrArg Fin.val hi
  exact ⟨i, Fin.ext hvi⟩

private lemma sum_eq_add_sum_contractEmb {M : Type*} [AddCommMonoid M] {n : ℕ}
    (v : Fin n) (hn : n - 1 + 1 = n) (g : Fin n → M) :
    (∑ j : Fin n, g j) = g v + ∑ i : Fin (n - 1), g (contractEmb v hn i) := by
  have h1 : (∑ j : Fin n, g j) = ∑ j : Fin (n - 1 + 1), g (j.cast hn) :=
    Fintype.sum_equiv (finCongr hn.symm) _ _ fun j ↦ by simp
  rw [h1, Fin.sum_univ_succAbove (fun j : Fin (n - 1 + 1) ↦ g (j.cast hn)) (v.cast hn.symm)]
  rfl

private def contractLift {α : Type*} {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n)
    (a : α) (f : Fin (n - 1) → α) (j : Fin n) : α :=
  Fin.insertNth (α := fun _ ↦ α) (v.cast hn.symm) a f (j.cast hn.symm)

private lemma contractLift_self {α : Type*} {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n)
    (a : α) (f : Fin (n - 1) → α) : contractLift v hn a f v = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ α) (v.cast hn.symm) a f

private lemma contractLift_emb {α : Type*} {n : ℕ} (v : Fin n) (hn : n - 1 + 1 = n)
    (a : α) (f : Fin (n - 1) → α) (i : Fin (n - 1)) :
    contractLift v hn a f (contractEmb v hn i) = f i := by
  dsimp only [contractLift, contractEmb]
  have hcast : (((v.cast hn.symm).succAbove i).cast hn).cast hn.symm =
      (v.cast hn.symm).succAbove i := Fin.ext rfl
  rw [hcast]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) (v.cast hn.symm) a f i

/-! ### Part 1: $M^\natural$-Concavity of Assignment Valuations -/

private def unitSteps : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

private lemma mem_unitSteps_iff {d : ℤ × ℤ} :
    d ∈ unitSteps ↔ d = (0, 0) ∨ d = (1, 0) ∨ d = (0, 1) := by
  simp [unitSteps]

private def validSteps (Φ : ℤ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  unitSteps.filter fun d ↦ 0 ≤ x.1 - d.1 ∧ 0 ≤ x.2 - d.2 ∧ (x.1 - d.1) + (x.2 - d.2) ≤ Φ

private lemma mem_validSteps_iff {Φ : ℤ} {x d : ℤ × ℤ} :
    d ∈ validSteps Φ x ↔ d ∈ unitSteps ∧ (x.1 - d.1, x.2 - d.2) ∈ triangleGrid Φ := by
  simp [validSteps, mem_triangleGrid_iff]

private noncomputable def addUnitAgent (Φ : ℤ) (f : ℤ × ℤ → ℝ) (w : ℝ × ℝ) (x : ℤ × ℤ) : ℝ :=
  if h : (validSteps Φ x).Nonempty then
    (validSteps Φ x).sup' h fun d ↦ f (x.1 - d.1, x.2 - d.2) + slopePair w d
  else 0

private lemma le_addUnitAgent {Φ : ℤ} {f : ℤ × ℤ → ℝ} {w : ℝ × ℝ} {x d : ℤ × ℤ}
    (hd : d ∈ unitSteps) (hmem : (x.1 - d.1, x.2 - d.2) ∈ triangleGrid Φ) :
    f (x.1 - d.1, x.2 - d.2) + slopePair w d ≤ addUnitAgent Φ f w x := by
  have hm : d ∈ validSteps Φ x := mem_validSteps_iff.mpr ⟨hd, hmem⟩
  have hne : (validSteps Φ x).Nonempty := ⟨d, hm⟩
  simp only [addUnitAgent, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun d ↦ f (x.1 - d.1, x.2 - d.2) + slopePair w d) hm

private lemma exists_addUnitAgent_eq {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ} {w : ℝ × ℝ}
    {x : ℤ × ℤ} (hx : x ∈ triangleGrid (Φ + 1)) :
    ∃ d ∈ unitSteps, (x.1 - d.1, x.2 - d.2) ∈ triangleGrid Φ ∧
      addUnitAgent Φ f w x = f (x.1 - d.1, x.2 - d.2) + slopePair w d := by
  rw [mem_triangleGrid_iff] at hx
  have hne : (validSteps Φ x).Nonempty := by
    by_cases hsum : x.1 + x.2 ≤ Φ
    · exact ⟨(0, 0), mem_validSteps_iff.mpr
        ⟨by simp [unitSteps], by rw [mem_triangleGrid_iff]; omega⟩⟩
    · by_cases hx1 : 1 ≤ x.1
      · exact ⟨(1, 0), mem_validSteps_iff.mpr
          ⟨by simp [unitSteps], by rw [mem_triangleGrid_iff]; omega⟩⟩
      · exact ⟨(0, 1), mem_validSteps_iff.mpr
          ⟨by simp [unitSteps], by rw [mem_triangleGrid_iff]; omega⟩⟩
  obtain ⟨d, hd, hmax⟩ := (validSteps Φ x).exists_mem_eq_sup'
    hne (fun d ↦ f (x.1 - d.1, x.2 - d.2) + slopePair w d)
  rw [mem_validSteps_iff] at hd
  exact ⟨d, hd.1, hd.2, by simp only [addUnitAgent, hne, ↓reduceDIte, hmax]⟩

private lemma addUnitAgent_swap (Φ : ℤ) (f : ℤ × ℤ → ℝ) (w : ℝ × ℝ) (x : ℤ × ℤ) :
    addUnitAgent Φ (fun u ↦ f (u.2, u.1)) (w.2, w.1) (x.2, x.1) = addUnitAgent Φ f w x := by
  have hswap_mem : ∀ d : ℤ × ℤ, d ∈ validSteps Φ x ↔ (d.2, d.1) ∈ validSteps Φ (x.2, x.1) := by
    rintro ⟨d1, d2⟩
    simp only [mem_validSteps_iff, mem_unitSteps_iff, mem_triangleGrid_iff, Prod.mk.injEq]; omega
  unfold addUnitAgent
  by_cases h1 : (validSteps Φ x).Nonempty
  · have h2 : (validSteps Φ (x.2, x.1)).Nonempty := by
      obtain ⟨d, hd⟩ := h1; exact ⟨(d.2, d.1), (hswap_mem d).mp hd⟩
    simp only [h1, h2, ↓reduceDIte]
    refine le_antisymm (Finset.sup'_le _ _ fun d hd ↦ ?_) (Finset.sup'_le _ _ fun d hd ↦ ?_)
    · have hd' : (d.2, d.1) ∈ validSteps Φ x := by simpa using (hswap_mem (d.2, d.1)).mpr hd
      have hle := Finset.le_sup' (fun d ↦ f (x.1 - d.1, x.2 - d.2) + slopePair w d) hd'
      rw [slopePair_def] at hle ⊢; linarith
    · have hle := Finset.le_sup'
        (fun d ↦ f (x.1 - d.2, x.2 - d.1) + slopePair (w.2, w.1) d) ((hswap_mem d).mp hd)
      rw [slopePair_def] at hle ⊢; linarith
  · have h2 : ¬(validSteps Φ (x.2, x.1)).Nonempty := fun ⟨d, hd⟩ ↦
      h1 ⟨(d.2, d.1), (hswap_mem (d.2, d.1)).mpr (by simpa using hd)⟩
    simp [h1, h2]

private lemma satisfiesLocalMNaturalIneq_swap {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : SatisfiesLocalMNaturalIneq Φ f) :
    SatisfiesLocalMNaturalIneq Φ (fun x ↦ f (x.2, x.1)) := by
  rw [satisfiesLocalMNaturalIneq_def] at hf ⊢
  intro k h hk hh hkh
  obtain ⟨h1, h2, h3⟩ := hf h k hh hk (by omega)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma addUnitAgent_ineq1 {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : SatisfiesLocalMNaturalIneq Φ f) (w : ℝ × ℝ) {k h : ℤ}
    (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 1) :
    addUnitAgent Φ f w (k, h) + addUnitAgent Φ f w (k + 1, h + 1) ≤
      addUnitAgent Φ f w (k + 1, h) + addUnitAgent Φ f w (k, h + 1) := by
  obtain ⟨d₁, hd₁, hm₁, heq₁⟩ := exists_addUnitAgent_eq hΦ (f := f) (w := w)
    (by rw [mem_triangleGrid_iff]; omega : (k, h) ∈ triangleGrid (Φ + 1))
  obtain ⟨d₂, hd₂, hm₂, heq₂⟩ := exists_addUnitAgent_eq hΦ (f := f) (w := w)
    (by rw [mem_triangleGrid_iff]; omega : (k + 1, h + 1) ∈ triangleGrid (Φ + 1))
  rw [heq₁, heq₂]; rw [mem_triangleGrid_iff] at hm₁ hm₂
  have hfloc := (satisfiesLocalMNaturalIneq_def Φ f) ▸ hf
  have h30 : ∀ (d₃ : ℤ × ℤ), d₃ ∈ unitSteps → 0 ≤ k + 1 - d₃.1 → 0 ≤ h - d₃.2 →
      k + 1 - d₃.1 + (h - d₃.2) ≤ Φ →
      f (k + 1 - d₃.1, h - d₃.2) + slopePair w d₃ ≤ addUnitAgent Φ f w (k + 1, h) :=
    fun _ hd _ _ _ ↦ le_addUnitAgent (x := (k + 1, h)) hd (by rw [mem_triangleGrid_iff]; omega)
  have h40 : ∀ (d₄ : ℤ × ℤ), d₄ ∈ unitSteps → 0 ≤ k - d₄.1 → 0 ≤ h + 1 - d₄.2 →
      k - d₄.1 + (h + 1 - d₄.2) ≤ Φ →
      f (k - d₄.1, h + 1 - d₄.2) + slopePair w d₄ ≤ addUnitAgent Φ f w (k, h + 1) :=
    fun _ hd _ _ _ ↦ le_addUnitAgent (x := (k, h + 1)) hd (by rw [mem_triangleGrid_iff]; omega)
  have u0 : (0, 0) ∈ unitSteps := by simp [unitSteps]
  have u1 : (1, 0) ∈ unitSteps := by simp [unitSteps]
  have u2 : (0, 1) ∈ unitSteps := by simp [unitSteps]
  rw [mem_unitSteps_iff] at hd₁ hd₂
  rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl
  · have h3 := h30 (0, 0) u0 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have := (hfloc k h hk hh (by omega)).1
    simp only [sub_zero, slopePair_def, Int.cast_zero, mul_zero, add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    rw [show k + 1 - 1 = k by ring] at h3 ⊢
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 0) u0 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    rw [show h + 1 - 1 = h by ring] at h4 ⊢
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero, zero_add] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have ha := delta1_step_snd hf hk hh (by omega)
    have hb := delta1_step_fst hf (k := k - 1) (h := h) (by omega) hh (by omega)
    rw [delta1_def, delta1_def] at ha hb; rw [show k - 1 + 1 = k by ring] at hb
    rw [show k + 1 - 1 = k by ring] at h3
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (1, 0) u1 (by omega) (by omega) (by omega)
    have hi := (hfloc (k - 1) h (by omega) hh (by omega)).1
    rw [show k - 1 + 1 = k by ring] at hi; rw [show k + 1 - 1 = k by ring] at h3 ⊢
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have hb := delta1_step_fst hf (k := k - 1) (h := h) (by omega) hh (by omega)
    rw [delta1_def, delta1_def, show k - 1 + 1 = k by ring] at hb
    rw [show k + 1 - 1 = k by ring] at h3; rw [show h + 1 - 1 = h by ring] at h4 ⊢
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 0) u0 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have ha := delta2_step_fst hf hk hh (by omega)
    have hb := delta2_step_snd hf (k := k) (h := h - 1) hk (by omega) (by omega)
    rw [delta2_def, delta2_def] at ha hb; rw [show h - 1 + 1 = h by ring] at hb
    rw [show h + 1 - 1 = h by ring] at h4
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero, zero_add] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have hb := delta2_step_snd hf (k := k) (h := h - 1) hk (by omega) (by omega)
    rw [delta2_def, delta2_def, show h - 1 + 1 = h by ring] at hb
    rw [show k + 1 - 1 = k by ring] at h3 ⊢; rw [show h + 1 - 1 = h by ring] at h4
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 1) u2 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have hi := (hfloc k (h - 1) hk (by omega) (by omega)).1
    rw [show h - 1 + 1 = h by ring] at hi; rw [show h + 1 - 1 = h by ring] at h4 ⊢
    simp only [sub_zero] at h3 h4 ⊢; linarith

private lemma addUnitAgent_ineq2 {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : SatisfiesLocalMNaturalIneq Φ f) (w : ℝ × ℝ) {k h : ℤ}
    (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 1) :
    addUnitAgent Φ f w (k, h + 1) + addUnitAgent Φ f w (k + 2, h) ≤
      addUnitAgent Φ f w (k + 1, h + 1) + addUnitAgent Φ f w (k + 1, h) := by
  obtain ⟨d₁, hd₁, hm₁, heq₁⟩ := exists_addUnitAgent_eq hΦ (f := f) (w := w)
    (by rw [mem_triangleGrid_iff]; omega : (k, h + 1) ∈ triangleGrid (Φ + 1))
  obtain ⟨d₂, hd₂, hm₂, heq₂⟩ := exists_addUnitAgent_eq hΦ (f := f) (w := w)
    (by rw [mem_triangleGrid_iff]; omega : (k + 2, h) ∈ triangleGrid (Φ + 1))
  rw [heq₁, heq₂]; rw [mem_triangleGrid_iff] at hm₁ hm₂
  have hfloc := (satisfiesLocalMNaturalIneq_def Φ f) ▸ hf
  have h30 : ∀ (d₃ : ℤ × ℤ), d₃ ∈ unitSteps → 0 ≤ k + 1 - d₃.1 → 0 ≤ h + 1 - d₃.2 →
      k + 1 - d₃.1 + (h + 1 - d₃.2) ≤ Φ →
      f (k + 1 - d₃.1, h + 1 - d₃.2) + slopePair w d₃ ≤ addUnitAgent Φ f w (k + 1, h + 1) :=
    fun _ hd _ _ _ ↦ le_addUnitAgent (x := (k + 1, h + 1)) hd (by rw [mem_triangleGrid_iff]; omega)
  have h40 : ∀ (d₄ : ℤ × ℤ), d₄ ∈ unitSteps → 0 ≤ k + 1 - d₄.1 → 0 ≤ h - d₄.2 →
      k + 1 - d₄.1 + (h - d₄.2) ≤ Φ →
      f (k + 1 - d₄.1, h - d₄.2) + slopePair w d₄ ≤ addUnitAgent Φ f w (k + 1, h) :=
    fun _ hd _ _ _ ↦ le_addUnitAgent (x := (k + 1, h)) hd (by rw [mem_triangleGrid_iff]; omega)
  have u0 : (0, 0) ∈ unitSteps := by simp [unitSteps]
  have u1 : (1, 0) ∈ unitSteps := by simp [unitSteps]
  have u2 : (0, 1) ∈ unitSteps := by simp [unitSteps]
  rw [mem_unitSteps_iff] at hd₁ hd₂
  rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl
  · have h3 := h30 (0, 0) u0 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have := (hfloc k h hk hh (by omega)).2.1
    simp only [sub_zero, slopePair_def, Int.cast_zero, mul_zero, add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    rw [show k + 2 - 1 = k + 1 by ring]; rw [show k + 1 - 1 = k by ring] at h3
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 1) u2 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have ha := delta12_step_fst hf (k := k) (h := h - 1) hk (by omega) (by omega)
    have hb := delta12_step_snd hf (k := k) (h := h - 1) hk (by omega) (by omega)
    rw [delta12_def, delta12_def] at ha hb
    rw [show k + 1 + 1 = k + 2 by ring, show h - 1 + 1 = h by ring] at ha
    rw [show h - 1 + 1 = h by ring] at hb; rw [show h + 1 - 1 = h by ring] at h3
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero, zero_add] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have ha := delta1_step_diag hf hk hh (by omega)
    have hb := delta1_step_fst hf (k := k - 1) (h := h + 1) (by omega) (by omega) (by omega)
    rw [delta1_def, delta1_def] at ha hb; rw [show k + 1 + 1 = k + 2 by ring] at ha
    rw [show k - 1 + 1 = k by ring] at hb; rw [show k + 1 - 1 = k by ring] at h3
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (1, 0) u1 (by omega) (by omega) (by omega)
    have hi := (hfloc (k - 1) h (by omega) hh (by omega)).2.1
    rw [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at hi
    rw [show k + 2 - 1 = k + 1 by ring]; rw [show k + 1 - 1 = k by ring] at h3 h4
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (1, 0) u1 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have ha := delta1_step_diag hf (k := k) (h := h - 1) hk (by omega) (by omega)
    have hb := delta1_step_diag hf (k := k - 1) (h := h) (by omega) hh (by omega)
    rw [delta1_def, delta1_def] at ha hb
    rw [show k + 1 + 1 = k + 2 by ring, show h - 1 + 1 = h by ring] at ha
    rw [show k - 1 + 1 = k by ring] at hb; rw [show k + 1 - 1 = k by ring] at h3
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 1) u2 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 0) u0 (by omega) (by omega) (by omega)
    have ha := delta1_step_fst hf hk hh (by omega)
    rw [delta1_def, delta1_def, show k + 1 + 1 = k + 2 by ring] at ha
    rw [show h + 1 - 1 = h by ring] at h3 ⊢
    simp only [sub_zero, slopePair_def, Int.cast_zero, Int.cast_one, mul_zero, mul_one,
      add_zero, zero_add] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 1) u2 (by omega) (by omega) (by omega)
    have h4 := h40 (1, 0) u1 (by omega) (by omega) (by omega)
    rw [show h + 1 - 1 = h by ring, show k + 2 - 1 = k + 1 by ring]
    rw [show h + 1 - 1 = h by ring] at h3; rw [show k + 1 - 1 = k by ring] at h4
    simp only [sub_zero] at h3 h4 ⊢; linarith
  · have h3 := h30 (0, 1) u2 (by omega) (by omega) (by omega)
    have h4 := h40 (0, 1) u2 (by omega) (by omega) (by omega)
    have hi := (hfloc k (h - 1) hk (by omega) (by omega)).2.1
    rw [show h - 1 + 1 = h by ring] at hi; rw [show h + 1 - 1 = h by ring] at h3 ⊢
    simp only [sub_zero] at h3 h4 ⊢; linarith

private lemma isMNaturalConcave_addUnitAgent {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (w : ℝ × ℝ) :
    IsMNaturalConcave (Φ + 1) (addUnitAgent Φ f w) := by
  rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq] at hf ⊢
  rw [satisfiesLocalMNaturalIneq_def]
  intro k h hk hh hkh
  have hkh' : k + h ≤ Φ - 1 := by omega
  refine ⟨addUnitAgent_ineq1 hΦ hf w hk hh hkh', addUnitAgent_ineq2 hΦ hf w hk hh hkh', ?_⟩
  have hswap := addUnitAgent_ineq2 hΦ (satisfiesLocalMNaturalIneq_swap hf) (w.2, w.1) hh hk
    (by omega)
  rw [addUnitAgent_swap Φ f w (k + 1, h), addUnitAgent_swap Φ f w (k, h + 2),
    addUnitAgent_swap Φ f w (k + 1, h + 1), addUnitAgent_swap Φ f w (k, h + 1)] at hswap
  exact hswap

/-- Two functions agreeing on $T_\Phi$ share $M^\natural$-concavity on $T_\Phi$. -/
lemma isMNaturalConcave_congr {Φ : ℤ} {f g : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hfg : ∀ x ∈ triangleGrid Φ, f x = g x) :
    IsMNaturalConcave Φ g := by
  rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq, satisfiesLocalMNaturalIneq_def] at hf ⊢
  intro k h hk hh hkh
  have hmem : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b ≤ Φ → (a, b) ∈ triangleGrid Φ := fun _ _ _ _ _ ↦ by
    rw [mem_triangleGrid_iff]; omega
  rw [← hfg _ (hmem k h hk hh (by omega)), ← hfg _ (hmem (k + 1) h (by omega) hh (by omega)),
    ← hfg _ (hmem k (h + 1) hk (by omega) (by omega)),
    ← hfg _ (hmem (k + 1) (h + 1) (by omega) (by omega) (by omega)),
    ← hfg _ (hmem (k + 2) h (by omega) hh (by omega)),
    ← hfg _ (hmem k (h + 2) hk (by omega) (by omega))]
  exact hf k h hk hh hkh

private lemma sum_update_eq {α M : Type*} [Fintype α] [AddCommMonoid M]
    (i₀ : α) (f g : α → M) (hrest : ∀ i ≠ i₀, f i = g i) :
    (∑ i : α, f i) + g i₀ = (∑ i : α, g i) + f i₀ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1]
  abel

private lemma exists_peel_unit_agent (R : AssignmentRep) (hpos : 0 < R.totalSupply) :
    ∃ (R' : AssignmentRep) (w : ℝ × ℝ), R'.totalSupply + 1 = R.totalSupply ∧
      ∀ x ∈ triangleGrid (R.totalSupply : ℤ),
        R.valuation x = addUnitAgent (R'.totalSupply : ℤ) R'.valuation w x := by
  have hn_pos : 0 < R.numAgents := by
    by_contra h0; have hz : R.numAgents = 0 := by omega
    have ht : R.totalSupply = 0 := by rw [AssignmentRep.totalSupply_def]; simp [hz]
    omega
  let i₀ : Fin R.numAgents := ⟨0, hn_pos⟩
  by_cases hgt : 2 ≤ R.supply i₀
  · let R' : AssignmentRep :=
      { numAgents := R.numAgents, weights := R.weights
        supply := fun i ↦ if i = i₀ then R.supply i₀ - 1 else R.supply i
        supply_pos := fun i ↦ by split_ifs <;> [omega; exact R.supply_pos i] }
    have htot : R'.totalSupply + 1 = R.totalSupply := by
      rw [AssignmentRep.totalSupply_def, AssignmentRep.totalSupply_def]
      have h : (∑ i : Fin R.numAgents, R'.supply i) + R.supply i₀ =
          (∑ i : Fin R.numAgents, R.supply i) + (R.supply i₀ - 1) := by
        simpa [R'] using sum_update_eq i₀ R'.supply R.supply fun i hi ↦ by simp [R', hi]
      change (∑ i : Fin R.numAgents, R'.supply i) + 1 = ∑ i : Fin R.numAgents, R.supply i
      omega
    refine ⟨R', R.weights i₀, htot, fun x hx ↦ le_antisymm ?_ ?_⟩
    · obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hx
      rw [AssignmentRep.isFeasibleAlloc_def] at hy
      let d : ℤ × ℤ := if 1 ≤ (y i₀).1 then (1, 0) else if 1 ≤ (y i₀).2 then (0, 1) else (0, 0)
      let y' : Fin R.numAgents → ℕ × ℕ := fun i ↦
        if i = i₀ then ((y i₀).1 - d.1.toNat, (y i₀).2 - d.2.toNat) else y i
      have hd_mem : d ∈ unitSteps := by dsimp only [d]; split_ifs <;> simp [unitSteps]
      have hdp : (y i₀).1 - d.1.toNat + ((y i₀).2 - d.2.toNat) ≤ R.supply i₀ - 1 ∧
          (((y i₀).1 - d.1.toNat : ℕ) : ℤ) + d.1 = ((y i₀).1 : ℤ) ∧
          (((y i₀).2 - d.2.toNat : ℕ) : ℤ) + d.2 = ((y i₀).2 : ℤ) := by
        have := hy.2.2 i₀; dsimp only [d]; split_ifs <;> simp <;> omega
      have hy'_feas : R'.IsFeasibleAlloc (x.1 - d.1, x.2 - d.2) y' := by
        rw [AssignmentRep.isFeasibleAlloc_def]
        refine ⟨?_, ?_, fun i ↦ ?_⟩
        · have h := sum_update_eq i₀ (fun i ↦ ((y' i).1 : ℤ)) (fun i ↦ ((y i).1 : ℤ))
            fun i hi ↦ by simp [y', hi]
          simp only [y', ↓reduceIte] at h; change (∑ i : Fin R.numAgents, ((y' i).1 : ℤ)) = _
          linarith [hy.1, hdp.2.1]
        · have h := sum_update_eq i₀ (fun i ↦ ((y' i).2 : ℤ)) (fun i ↦ ((y i).2 : ℤ))
            fun i hi ↦ by simp [y', hi]
          simp only [y', ↓reduceIte] at h; change (∑ i : Fin R.numAgents, ((y' i).2 : ℤ)) = _
          linarith [hy.2.1, hdp.2.2]
        · dsimp only [R', y']; split_ifs <;> [exact hdp.1; exact hy.2.2 i]
      have hxm : (x.1 - d.1, x.2 - d.2) ∈ triangleGrid (R'.totalSupply : ℤ) :=
        (R'.feasibleAllocsFinset_nonempty_iff _).mp
          ⟨y', (R'.mem_feasibleAllocsFinset_iff _ _).mpr hy'_feas⟩
      have hwt : R.allocWeight y = R'.allocWeight y' + slopePair (R.weights i₀) d := by
        rw [AssignmentRep.allocWeight_def, AssignmentRep.allocWeight_def, slopePair_def]
        have h := sum_update_eq i₀
          (fun i : Fin R.numAgents ↦
            (R.weights i).1 * ((y' i).1 : ℝ) + (R.weights i).2 * ((y' i).2 : ℝ))
          (fun i : Fin R.numAgents ↦
            (R.weights i).1 * ((y i).1 : ℝ) + (R.weights i).2 * ((y i).2 : ℝ))
          fun i hi ↦ by simp [y', hi]
        have hc1 : (((y i₀).1 - d.1.toNat : ℕ) : ℝ) + (d.1 : ℝ) = ((y i₀).1 : ℝ) := by
          exact_mod_cast hdp.2.1
        have hc2 : (((y i₀).2 - d.2.toNat : ℕ) : ℝ) + (d.2 : ℝ) = ((y i₀).2 : ℝ) := by
          exact_mod_cast hdp.2.2
        simp only [y', ↓reduceIte] at h
        change (∑ i : Fin R.numAgents, _) = (∑ i : Fin R.numAgents, _) + _
        rw [← hc1, ← hc2] at h; linarith
      linarith [R'.allocWeight_le_valuation hy'_feas,
        le_addUnitAgent (Φ := (R'.totalSupply : ℤ)) (f := R'.valuation)
          (w := R.weights i₀) hd_mem hxm]
    · obtain ⟨d, hd, hmem, heq⟩ := exists_addUnitAgent_eq (Nat.cast_nonneg _)
        (f := R'.valuation) (w := R.weights i₀)
        (by rw [← htot, Nat.cast_add, Nat.cast_one] at hx; exact hx)
      rw [heq]; obtain ⟨y', hy', hyval⟩ := R'.exists_optimal_alloc hmem
      rw [AssignmentRep.isFeasibleAlloc_def] at hy'
      have hd_nn : 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ 1 := by
        rw [mem_unitSteps_iff] at hd; rcases hd with rfl | rfl | rfl <;> decide
      let y : Fin R.numAgents → ℕ × ℕ := fun i ↦
        if i = i₀ then ((y' i₀).1 + d.1.toNat, (y' i₀).2 + d.2.toNat) else y' i
      have hy_feas : R.IsFeasibleAlloc x y := by
        rw [AssignmentRep.isFeasibleAlloc_def]
        refine ⟨?_, ?_, fun i ↦ ?_⟩
        · have h := sum_update_eq i₀ (fun i ↦ ((y i).1 : ℤ)) (fun i ↦ ((y' i).1 : ℤ))
            fun i hi ↦ by simp [y, hi]
          have h1 : (∑ i : Fin R.numAgents, ((y' i).1 : ℤ)) = x.1 - d.1 := hy'.1
          simp only [y, ↓reduceIte, Nat.cast_add, Int.toNat_of_nonneg hd_nn.1] at h; linarith
        · have h := sum_update_eq i₀ (fun i ↦ ((y i).2 : ℤ)) (fun i ↦ ((y' i).2 : ℤ))
            fun i hi ↦ by simp [y, hi]
          have h2 : (∑ i : Fin R.numAgents, ((y' i).2 : ℤ)) = x.2 - d.2 := hy'.2.1
          simp only [y, ↓reduceIte, Nat.cast_add, Int.toNat_of_nonneg hd_nn.2.1] at h; linarith
        · have hc := hy'.2.2 i
          by_cases hi : i = i₀
          · subst hi; simp only [R', y, ↓reduceIte] at hc ⊢; omega
          · simp only [R', y, hi, ↓reduceIte] at hc ⊢; exact hc
      have hwt : R.allocWeight y = R'.allocWeight y' + slopePair (R.weights i₀) d := by
        rw [AssignmentRep.allocWeight_def, AssignmentRep.allocWeight_def, slopePair_def]
        have h := sum_update_eq i₀
          (fun i : Fin R.numAgents ↦
            (R.weights i).1 * ((y i).1 : ℝ) + (R.weights i).2 * ((y i).2 : ℝ))
          (fun i : Fin R.numAgents ↦
            (R.weights i).1 * ((y' i).1 : ℝ) + (R.weights i).2 * ((y' i).2 : ℝ))
          fun i hi ↦ by simp [y, hi]
        have hc1 : ((d.1.toNat : ℕ) : ℝ) = (d.1 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hd_nn.1
        have hc2 : ((d.2.toNat : ℕ) : ℝ) = (d.2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hd_nn.2.1
        simp only [y, ↓reduceIte, Nat.cast_add, hc1, hc2] at h
        change (∑ i : Fin R.numAgents, _) = (∑ i : Fin R.numAgents, _) + _; linarith
      linarith [R.allocWeight_le_valuation hy_feas]
  · have hsup1 : R.supply i₀ = 1 := by have := R.supply_pos i₀; omega
    have hn : R.numAgents - 1 + 1 = R.numAgents := Nat.sub_add_cancel hn_pos
    let R' : AssignmentRep :=
      { numAgents := R.numAgents - 1
        weights := fun j ↦ R.weights (contractEmb i₀ hn j)
        supply := fun j ↦ R.supply (contractEmb i₀ hn j)
        supply_pos := fun j ↦ R.supply_pos _ }
    have htot : R'.totalSupply + 1 = R.totalSupply := by
      rw [AssignmentRep.totalSupply_def, AssignmentRep.totalSupply_def,
        sum_eq_add_sum_contractEmb i₀ hn R.supply, hsup1, add_comm]
    refine ⟨R', R.weights i₀, htot, fun x hx ↦ le_antisymm ?_ ?_⟩
    · obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hx
      rw [AssignmentRep.isFeasibleAlloc_def] at hy
      let d : ℤ × ℤ := (((y i₀).1 : ℤ), ((y i₀).2 : ℤ))
      have hd_cap : (y i₀).1 + (y i₀).2 ≤ 1 := hsup1 ▸ hy.2.2 i₀
      have hd_mem : d ∈ unitSteps := by
        rw [mem_unitSteps_iff]
        have h1 : (y i₀).1 = 0 ∧ (y i₀).2 = 0 ∨ (y i₀).1 = 1 ∧ (y i₀).2 = 0 ∨
            (y i₀).1 = 0 ∧ (y i₀).2 = 1 := by omega
        rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [d, a, b]
      let y' : Fin (R.numAgents - 1) → ℕ × ℕ := fun j ↦ y (contractEmb i₀ hn j)
      have hy'_feas : R'.IsFeasibleAlloc (x.1 - d.1, x.2 - d.2) y' := by
        rw [AssignmentRep.isFeasibleAlloc_def]
        refine ⟨?_, ?_, fun j ↦ hy.2.2 (contractEmb i₀ hn j)⟩
        · have h1 := hy.1; rw [sum_eq_add_sum_contractEmb i₀ hn (fun j ↦ ((y j).1 : ℤ))] at h1
          dsimp only [d, y']; linarith
        · have h2 := hy.2.1; rw [sum_eq_add_sum_contractEmb i₀ hn (fun j ↦ ((y j).2 : ℤ))] at h2
          dsimp only [d, y']; linarith
      have hxm : (x.1 - d.1, x.2 - d.2) ∈ triangleGrid (R'.totalSupply : ℤ) :=
        (R'.feasibleAllocsFinset_nonempty_iff _).mp
          ⟨y', (R'.mem_feasibleAllocsFinset_iff _ _).mpr hy'_feas⟩
      have hwt : R.allocWeight y = R'.allocWeight y' + slopePair (R.weights i₀) d := by
        rw [AssignmentRep.allocWeight_def, AssignmentRep.allocWeight_def,
          sum_eq_add_sum_contractEmb i₀ hn, add_comm, slopePair_def]; rfl
      linarith [R'.allocWeight_le_valuation hy'_feas,
        le_addUnitAgent (Φ := (R'.totalSupply : ℤ)) (f := R'.valuation)
          (w := R.weights i₀) hd_mem hxm]
    · obtain ⟨d, hd, hmem, heq⟩ := exists_addUnitAgent_eq (Nat.cast_nonneg _)
        (f := R'.valuation) (w := R.weights i₀)
        (by rw [← htot, Nat.cast_add, Nat.cast_one] at hx; exact hx)
      rw [heq]; obtain ⟨y', hy', hyval⟩ := R'.exists_optimal_alloc hmem
      rw [AssignmentRep.isFeasibleAlloc_def] at hy'
      have hd_nn : 0 ≤ d.1 ∧ 0 ≤ d.2 ∧ d.1 + d.2 ≤ 1 := by
        rw [mem_unitSteps_iff] at hd; rcases hd with rfl | rfl | rfl <;> decide
      let y : Fin R.numAgents → ℕ × ℕ := contractLift i₀ hn (d.1.toNat, d.2.toNat) y'
      have hy_feas : R.IsFeasibleAlloc x y := by
        rw [AssignmentRep.isFeasibleAlloc_def]
        refine ⟨?_, ?_, fun j ↦ ?_⟩
        · rw [sum_eq_add_sum_contractEmb i₀ hn (fun j ↦ ((y j).1 : ℤ))]
          simp only [y, contractLift_self, contractLift_emb]
          rw [Int.toNat_of_nonneg hd_nn.1, hy'.1]; ring
        · rw [sum_eq_add_sum_contractEmb i₀ hn (fun j ↦ ((y j).2 : ℤ))]
          simp only [y, contractLift_self, contractLift_emb]
          rw [Int.toNat_of_nonneg hd_nn.2.1, hy'.2.1]; ring
        · by_cases hji : j = i₀
          · subst hji; simp only [y, contractLift_self, hsup1]; omega
          · obtain ⟨k, hk⟩ := exists_contractEmb_eq hji hn
            rw [← hk]; simp only [y, contractLift_emb]; exact hy'.2.2 k
      have hwt : R.allocWeight y = R'.allocWeight y' + slopePair (R.weights i₀) d := by
        rw [AssignmentRep.allocWeight_def, AssignmentRep.allocWeight_def,
          sum_eq_add_sum_contractEmb i₀ hn, add_comm, slopePair_def]
        simp only [y, contractLift_self, contractLift_emb, R']
        have hc1 : ((d.1.toNat : ℕ) : ℝ) = (d.1 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hd_nn.1
        have hc2 : ((d.2.toNat : ℕ) : ℝ) = (d.2 : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hd_nn.2.1
        rw [hc1, hc2]
      linarith [R.allocWeight_le_valuation hy_feas]

/-- Every bivariate multi-unit assignment valuation is $M^\natural$-concave on $T_\Phi$. -/
theorem AssignmentRep.isMNaturalConcave_valuation (R : AssignmentRep) :
    IsMNaturalConcave (R.totalSupply : ℤ) R.valuation := by
  suffices ∀ (N : ℕ) (R : AssignmentRep), R.totalSupply = N →
      IsMNaturalConcave (R.totalSupply : ℤ) R.valuation from this R.totalSupply R rfl
  intro N
  induction N with
  | zero =>
    intro R hN
    rw [hN, Nat.cast_zero, isMNaturalConcave_iff_satisfiesLocalMNaturalIneq,
      satisfiesLocalMNaturalIneq_def]
    intro k h hk hh hkh; omega
  | succ N ih =>
    intro R hN
    obtain ⟨R', w, htot, hval⟩ := exists_peel_unit_agent R (by omega)
    have hadd := isMNaturalConcave_addUnitAgent (Nat.cast_nonneg _) (ih R' (by omega)) w
    rw [show (R'.totalSupply : ℤ) + 1 = (R.totalSupply : ℤ) by exact_mod_cast htot] at hadd
    exact isMNaturalConcave_congr hadd fun x hx ↦ (hval x hx).symm

/-- Any function $f : T_\Phi \to \mathbb{R}$ that is a bivariate multi-unit assignment valuation
is $M^\natural$-concave on $T_\Phi$. -/
theorem IsAssignmentValuation.isMNaturalConcave {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsAssignmentValuation Φ f) : IsMNaturalConcave Φ f := by
  rw [isAssignmentValuation_def] at hf
  obtain ⟨R, hΦ, hval⟩ := hf
  exact isMNaturalConcave_congr (hΦ ▸ R.isMNaturalConcave_valuation) fun x hx ↦ (hval x hx).symm

/-! ### Part 2: Vertex Contraction and Irreducible Representations -/

/-- A bipartite market representation $R = (G, w, \varphi)$ is irreducible if all agents have
pairwise distinct ordered edge-weight vectors $(w(i, 1), w(i, 2)) \in \mathbb{R}^2$. -/
def AssignmentRep.IsIrreducible (R : AssignmentRep) : Prop :=
  Function.Injective R.weights

lemma AssignmentRep.isIrreducible_def (R : AssignmentRep) :
    R.IsIrreducible = Function.Injective R.weights := by rfl

/-- Contraction of agents `u` and `v`: deletes agent `v` and merges its supply into `u`. -/
def AssignmentRep.contract (R : AssignmentRep) (u v : Fin R.numAgents) : AssignmentRep where
  numAgents := R.numAgents - 1
  weights := fun i ↦ R.weights (contractEmb v (Nat.sub_add_cancel (Nat.pos_of_ne_zero
    (Fin.pos v).ne')) i)
  supply := fun i ↦
    let emb := contractEmb v (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos v).ne')) i
    if emb = u then R.supply u + R.supply v else R.supply emb
  supply_pos := fun i ↦ by
    dsimp only; split_ifs
    · exact Nat.add_pos_left (R.supply_pos u) _
    · exact R.supply_pos _

@[simp] lemma AssignmentRep.contract_numAgents (R : AssignmentRep) (u v : Fin R.numAgents) :
    (R.contract u v).numAgents = R.numAgents - 1 := by rfl

/-- Vertex contraction preserves the total supply $\Phi = \sum_{i \in V} \varphi(i)$. -/
theorem AssignmentRep.contract_totalSupply (R : AssignmentRep) {u v : Fin R.numAgents}
    (huv : u ≠ v) :
    (R.contract u v).totalSupply = R.totalSupply := by
  rw [totalSupply_def, totalSupply_def]
  have hn : R.numAgents - 1 + 1 = R.numAgents :=
    Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos v).ne')
  obtain ⟨u0, hu0⟩ := exists_contractEmb_eq huv hn
  have hiff : ∀ i : Fin (R.numAgents - 1), contractEmb v hn i = u ↔ i = u0 := fun i ↦
    ⟨fun h ↦ contractEmb_injective v hn (h.trans hu0.symm), fun h ↦ h ▸ hu0⟩
  have hstep : ∑ i : Fin (R.numAgents - 1),
      (if contractEmb v hn i = u then R.supply u + R.supply v
        else R.supply (contractEmb v hn i)) =
      ∑ i : Fin (R.numAgents - 1),
        (R.supply (contractEmb v hn i) + if i = u0 then R.supply v else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : i = u0
      · subst hi; simp [hu0]
      · simp [hi, mt (hiff i).mp hi]
  change (∑ i : Fin (R.numAgents - 1),
      if contractEmb v hn i = u then R.supply u + R.supply v
      else R.supply (contractEmb v hn i)) = ∑ j : Fin R.numAgents, R.supply j
  rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u0 (fun _ ↦ R.supply v)]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [sum_eq_add_sum_contractEmb v hn R.supply, add_comm]

/-- Vertex contraction preserves the assignment valuation at every point of $T_\Phi$. -/
theorem AssignmentRep.contract_valuation (R : AssignmentRep) {u v : Fin R.numAgents}
    (huv : u ≠ v) (hw : R.weights u = R.weights v) {x : ℤ × ℤ}
    (hx : x ∈ triangleGrid (R.totalSupply : ℤ)) :
    (R.contract u v).valuation x = R.valuation x := by
  let R' := R.contract u v
  have hn : R.numAgents - 1 + 1 = R.numAgents :=
    Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos v).ne')
  obtain ⟨u0, hu0⟩ := exists_contractEmb_eq huv hn
  have hiff : ∀ i : Fin (R.numAgents - 1), contractEmb v hn i = u ↔ i = u0 := fun i ↦
    ⟨fun h ↦ contractEmb_injective v hn (h.trans hu0.symm), fun h ↦ h ▸ hu0⟩
  have htot : R'.totalSupply = R.totalSupply := R.contract_totalSupply huv
  refine le_antisymm ?_ ?_
  · obtain ⟨y', hy', hy'val⟩ := R'.exists_optimal_alloc (htot.symm ▸ hx)
    rw [isFeasibleAlloc_def] at hy'
    have hu0_cap : (y' u0).1 + (y' u0).2 ≤ R.supply u + R.supply v := by
      simpa [R', contract, hu0] using hy'.2.2 u0
    let a1 := min (y' u0).1 (R.supply u)
    let b1 := (y' u0).1 - a1
    let a2 := min (y' u0).2 (R.supply u - a1)
    let b2 := (y' u0).2 - a2
    have hsplit : a1 + b1 = (y' u0).1 ∧ a2 + b2 = (y' u0).2 ∧
        a1 + a2 ≤ R.supply u ∧ b1 + b2 ≤ R.supply v := by omega
    let y : Fin R.numAgents → ℕ × ℕ :=
      contractLift v hn (b1, b2) fun i ↦ if i = u0 then (a1, a2) else y' i
    have hyv : y v = (b1, b2) := contractLift_self v hn _ _
    have hyemb : ∀ i : Fin (R.numAgents - 1),
        y (contractEmb v hn i) = if i = u0 then (a1, a2) else y' i :=
      contractLift_emb v hn _ _
    have hy_feas : R.IsFeasibleAlloc x y := by
      rw [isFeasibleAlloc_def]
      refine ⟨?_, ?_, fun j ↦ ?_⟩
      · rw [sum_eq_add_sum_contractEmb v hn (fun j ↦ ((y j).1 : ℤ)), hyv, ← hy'.1]
        have hs : ∑ i : Fin (R.numAgents - 1), ((y (contractEmb v hn i)).1 : ℤ) =
            ∑ i : Fin (R.numAgents - 1), (((y' i).1 : ℤ) - if i = u0 then (b1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hyemb i]; split_ifs with hi <;> [subst hi; skip] <;> [omega; simp]
        rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u0]; simp; rfl
      · rw [sum_eq_add_sum_contractEmb v hn (fun j ↦ ((y j).2 : ℤ)), hyv, ← hy'.2.1]
        have hs : ∑ i : Fin (R.numAgents - 1), ((y (contractEmb v hn i)).2 : ℤ) =
            ∑ i : Fin (R.numAgents - 1), (((y' i).2 : ℤ) - if i = u0 then (b2 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hyemb i]; split_ifs with hi <;> [subst hi; skip] <;> [omega; simp]
        rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u0]; simp; rfl
      · by_cases hjv : j = v
        · subst hjv; rw [hyv]; exact hsplit.2.2.2
        · obtain ⟨i, hi⟩ := exists_contractEmb_eq hjv hn
          rw [← hi, hyemb i]
          split_ifs with hiu
          · subst hiu; rw [hu0]; exact hsplit.2.2.1
          · simpa [R', contract, mt (hiff i).mp hiu] using hy'.2.2 i
    have hwt : R.allocWeight y = R'.allocWeight y' := by
      rw [allocWeight_def, allocWeight_def, sum_eq_add_sum_contractEmb v hn, hyv]
      have hterm : (R.weights v).1 * (b1 : ℝ) + (R.weights v).2 * (b2 : ℝ) =
          ∑ i : Fin (R.numAgents - 1),
            if i = u0 then (R.weights u).1 * (b1 : ℝ) + (R.weights u).2 * (b2 : ℝ) else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ u0, hw]; simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hyemb i]
      change (if i = u0 then (R.weights u).1 * (b1 : ℝ) + (R.weights u).2 * (b2 : ℝ) else 0) +
          ((R.weights (contractEmb v hn i)).1 * (((if i = u0 then (a1, a2) else y' i).1 : ℕ) : ℝ) +
           (R.weights (contractEmb v hn i)).2 * (((if i = u0 then (a1, a2) else y' i).2 : ℕ) : ℝ)) =
        (R.weights (contractEmb v hn i)).1 * ((y' i).1 : ℝ) +
          (R.weights (contractEmb v hn i)).2 * ((y' i).2 : ℝ)
      by_cases hi : i = u0
      · subst hi; simp only [↓reduceIte, hu0]
        have hc1 : (a1 : ℝ) + (b1 : ℝ) = ((y' i).1 : ℝ) := by exact_mod_cast hsplit.1
        have hc2 : (a2 : ℝ) + (b2 : ℝ) = ((y' i).2 : ℝ) := by exact_mod_cast hsplit.2.1
        rw [← hc1, ← hc2]; ring
      · simp [hi]
    rw [← hy'val, ← hwt]; exact R.allocWeight_le_valuation hy_feas
  · obtain ⟨y, hy, hyval⟩ := R.exists_optimal_alloc hx
    rw [isFeasibleAlloc_def] at hy
    let u0' : Fin R'.numAgents := u0
    let y' : Fin R'.numAgents → ℕ × ℕ := fun i ↦
      if i = u0' then ((y u).1 + (y v).1, (y u).2 + (y v).2) else y (contractEmb v hn i)
    have hy'_feas : R'.IsFeasibleAlloc x y' := by
      rw [isFeasibleAlloc_def]
      refine ⟨?_, ?_, fun i ↦ ?_⟩
      · rw [← hy.1, sum_eq_add_sum_contractEmb v hn (fun j ↦ ((y j).1 : ℤ))]
        have hs : ∑ i : Fin R'.numAgents, ((y' i).1 : ℤ) =
            ∑ i : Fin R'.numAgents,
              (((y (contractEmb v hn i)).1 : ℤ) + if i = u0' then ((y v).1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i = u0'
            · subst hi; simp [y', u0', hu0]
            · simp [y', hi]
        rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u0']; simp [add_comm]; rfl
      · rw [← hy.2.1, sum_eq_add_sum_contractEmb v hn (fun j ↦ ((y j).2 : ℤ))]
        have hs : ∑ i : Fin R'.numAgents, ((y' i).2 : ℤ) =
            ∑ i : Fin R'.numAgents,
              (((y (contractEmb v hn i)).2 : ℤ) + if i = u0' then ((y v).2 : ℤ) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i = u0'
            · subst hi; simp [y', u0', hu0]
            · simp [y', hi]
        rw [hs, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u0']; simp [add_comm]; rfl
      · by_cases hi : i = u0'
        · subst hi
          have hy' : y' i = ((y u).1 + (y v).1, (y u).2 + (y v).2) := ite_eq_left rfl
          have hR' : R'.supply i = R.supply u + R.supply v := by
            simp only [R', contract, hu0, ↓reduceIte]
          rw [hy', hR']
          have := hy.2.2 u; have := hy.2.2 v; omega
        · have hne : contractEmb v hn i ≠ u := mt (hiff i).mp hi
          have hy' : y' i = y (contractEmb v hn i) := by simp only [y', hi, ↓reduceIte]
          have hR' : R'.supply i = R.supply (contractEmb v hn i) := by
            simp only [R', contract, hne, ↓reduceIte]
          rw [hy', hR']
          exact hy.2.2 (contractEmb v hn i)
    have hwt : R'.allocWeight y' = R.allocWeight y := by
      rw [allocWeight_def, allocWeight_def, sum_eq_add_sum_contractEmb v hn]
      have hterm : (R.weights v).1 * ((y v).1 : ℝ) + (R.weights v).2 * ((y v).2 : ℝ) =
          ∑ i : Fin R'.numAgents,
            if i = u0' then (R.weights u).1 * ((y v).1 : ℝ) + (R.weights u).2 * ((y v).2 : ℝ)
            else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ u0', hw]; simp
      rw [hterm]
      change (∑ i : Fin R'.numAgents, _) = (∑ i : Fin R'.numAgents, _) + ∑ i : Fin R'.numAgents, _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (R.weights (contractEmb v hn i)).1 * ((y' i).1 : ℝ) +
          (R.weights (contractEmb v hn i)).2 * ((y' i).2 : ℝ) = _
      by_cases hi : i = u0'
      · subst hi; simp only [y', u0', hu0, ↓reduceIte, Nat.cast_add]; ring
      · simp [y', hi]
    rw [← hyval, ← hwt]; exact R'.allocWeight_le_valuation hy'_feas

/-- Every bipartite market representation can be contracted into an irreducible representation
with the same total supply and the same valuation on $T_\Phi$. -/
theorem AssignmentRep.exists_irreducible_rep (R : AssignmentRep) :
    ∃ R' : AssignmentRep, R'.IsIrreducible ∧ R'.totalSupply = R.totalSupply ∧
      ∀ x ∈ triangleGrid (R.totalSupply : ℤ), R'.valuation x = R.valuation x := by
  suffices ∀ (n : ℕ) (R : AssignmentRep), R.numAgents = n →
      ∃ R' : AssignmentRep, R'.IsIrreducible ∧ R'.totalSupply = R.totalSupply ∧
        ∀ x ∈ triangleGrid (R.totalSupply : ℤ), R'.valuation x = R.valuation x from
    this R.numAgents R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hn
    by_cases hirr : R.IsIrreducible
    · exact ⟨R, hirr, rfl, fun _ _ ↦ rfl⟩
    · rw [isIrreducible_def, Function.Injective] at hirr; push Not at hirr
      obtain ⟨u, v, hw, huv⟩ := hirr
      have hlt : (R.contract u v).numAgents < n := by
        rw [contract_numAgents, hn]
        exact Nat.sub_lt (hn ▸ Nat.pos_of_ne_zero (Fin.pos v).ne') Nat.one_pos
      obtain ⟨R', hR'irr, hR'tot, hR'val⟩ :=
        ih (R.contract u v).numAgents hlt (R.contract u v) rfl
      have hctot := R.contract_totalSupply huv
      refine ⟨R', hR'irr, hR'tot.trans hctot, fun x hx ↦ ?_⟩
      rw [hR'val x (hctot.symm ▸ hx), R.contract_valuation huv hw hx]

/-! ### Part 3: Proposition 3.1 and Corollary 3.2 -/

lemma AssignmentRep.setTypeIndex_maximizerFinset_eq_zero_of_forall_ne (R : AssignmentRep)
    {p : ℝ × ℝ} (hp : ∀ i : Fin R.numAgents, p ≠ R.weights i) :
    setTypeIndex (maximizerFinset (R.totalSupply : ℤ) R.valuation p) = 0 := by
  rw [R.setTypeIndex_maximizerFinset p]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hp i)

lemma AssignmentRep.setTypeIndex_maximizerFinset_of_isIrreducible {R : AssignmentRep}
    (hR : R.IsIrreducible) (i : Fin R.numAgents) :
    setTypeIndex (maximizerFinset (R.totalSupply : ℤ) R.valuation (R.weights i)) =
      (R.supply i : ℤ) := by
  rw [R.setTypeIndex_maximizerFinset (R.weights i)]
  rw [isIrreducible_def] at hR
  have hcongr : ∑ j : Fin R.numAgents,
      (if R.weights i = R.weights j then (R.supply j : ℤ) else 0) =
      ∑ j : Fin R.numAgents, if j = i then (R.supply j : ℤ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, show R.weights i ≠ R.weights j from fun h ↦ hij (hR h.symm)]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ i]; simp

/-- **Proposition 3.1**: For an irreducible representation $R = (G, w, \varphi)$ and any slope
vector $p \in \mathbb{R}^2$ (in particular, any $p$ whose maximizer set $D_f(p)$ is
two-dimensional):
1. If $p \neq w(i)$ for all $i \in V$, then $D_f(p)$ is of zero-type.
2. If $p = w(i_p)$ for some $i_p \in V$, then $D_f(p)$ is two-dimensional and of positive-type,
   $i_p$ is unique, $\mathrm{setTypeIndex}(D_f(p)) = \varphi(i_p)$, and
   $\ell_{\mathrm{LH}}(D_f(p)) - \ell_{\mathrm{UH}}(D_f(p)) = \varphi(i_p)$. -/
theorem prop_relation_weight_slope_and_supply {R : AssignmentRep} (hR : R.IsIrreducible)
    (p : ℝ × ℝ) :
    ((∀ i : Fin R.numAgents, p ≠ R.weights i) →
      IsZeroTypeSet (maximizerFinset (R.totalSupply : ℤ) R.valuation p)) ∧
    ((∃ i : Fin R.numAgents, p = R.weights i) →
      IsTwoDimensional (maximizerFinset (R.totalSupply : ℤ) R.valuation p) ∧
      IsPositiveTypeSet (maximizerFinset (R.totalSupply : ℤ) R.valuation p) ∧
      ∃! i : Fin R.numAgents,
        p = R.weights i ∧
        setTypeIndex (maximizerFinset (R.totalSupply : ℤ) R.valuation p) = (R.supply i : ℤ) ∧
        setLenLH (maximizerFinset (R.totalSupply : ℤ) R.valuation p) -
          setLenUH (maximizerFinset (R.totalSupply : ℤ) R.valuation p) = (R.supply i : ℝ)) := by
  refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [isZeroTypeSet_iff]
    exact R.setTypeIndex_maximizerFinset_eq_zero_of_forall_ne hp
  have h2d : IsTwoDimensional (maximizerFinset (R.totalSupply : ℤ) R.valuation p) :=
    hi ▸ R.isTwoDimensional_maximizerFinset_of_weight i
  have hidx : setTypeIndex (maximizerFinset (R.totalSupply : ℤ) R.valuation p) =
      (R.supply i : ℤ) := hi ▸ R.setTypeIndex_maximizerFinset_of_isIrreducible hR i
  have hlen : setLenLH (maximizerFinset (R.totalSupply : ℤ) R.valuation p) -
      setLenUH (maximizerFinset (R.totalSupply : ℤ) R.valuation p) = (R.supply i : ℝ) := by
    rw [setLenLH_sub_setLenUH, hidx]; exact_mod_cast rfl
  refine ⟨h2d, by rw [isPositiveTypeSet_iff, hidx]; exact_mod_cast R.supply_pos i,
    ⟨i, ⟨hi, hidx, hlen⟩, fun j ⟨hj, _, _⟩ ↦ ?_⟩⟩
  rw [AssignmentRep.isIrreducible_def] at hR; exact hR (hj.symm.trans hi)

/-- Two functions agreeing on $T_\Phi$ have the same maximizer set at every slope $p$. -/
lemma maximizerFinset_congr {Φ : ℤ} {f g : ℤ × ℤ → ℝ}
    (hfg : ∀ x ∈ triangleGrid Φ, f x = g x) (p : ℝ × ℝ) :
    maximizerFinset Φ f p = maximizerFinset Φ g p := by
  ext x; simp only [mem_maximizerFinset_iff, tiltedVal_def]
  exact ⟨fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦ by rw [← hfg x hx, ← hfg y hy]; exact hm y hy⟩,
    fun ⟨hx, hm⟩ ↦ ⟨hx, fun y hy ↦ by rw [hfg x hx, hfg y hy]; exact hm y hy⟩⟩

/-- **Corollary 3.2**: Any two irreducible representations of the same bivariate multi-unit
assignment valuation on $T_\Phi$ coincide up to a bijection of agents preserving edge weights and
supplies. -/
theorem unique_irreducible_representation {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    {R₁ R₂ : AssignmentRep} (hR₁ : R₁.IsIrreducible) (hR₂ : R₂.IsIrreducible)
    (hΦ₁ : (R₁.totalSupply : ℤ) = Φ) (hΦ₂ : (R₂.totalSupply : ℤ) = Φ)
    (hf₁ : ∀ x ∈ triangleGrid Φ, f x = R₁.valuation x)
    (hf₂ : ∀ x ∈ triangleGrid Φ, f x = R₂.valuation x) :
    ∃ e : Fin R₁.numAgents ≃ Fin R₂.numAgents,
      ∀ i : Fin R₁.numAgents, R₂.weights (e i) = R₁.weights i ∧ R₂.supply (e i) = R₁.supply i := by
  have hmax_eq : ∀ p : ℝ × ℝ,
      maximizerFinset (R₁.totalSupply : ℤ) R₁.valuation p =
      maximizerFinset (R₂.totalSupply : ℤ) R₂.valuation p := fun p ↦ by
    rw [hΦ₁, hΦ₂]; exact maximizerFinset_congr (fun x hx ↦ (hf₁ x hx).symm.trans (hf₂ x hx)) p
  have h12 : ∀ i : Fin R₁.numAgents, ∃ j : Fin R₂.numAgents, R₂.weights j = R₁.weights i := by
    intro i; by_contra hno; push Not at hno
    have h0 := R₂.setTypeIndex_maximizerFinset_eq_zero_of_forall_ne (fun j ↦ (hno j).symm)
    rw [← hmax_eq (R₁.weights i), R₁.setTypeIndex_maximizerFinset_of_isIrreducible hR₁ i] at h0
    have := R₁.supply_pos i; omega
  have h21 : ∀ j : Fin R₂.numAgents, ∃ i : Fin R₁.numAgents, R₁.weights i = R₂.weights j := by
    intro j; by_contra hno; push Not at hno
    have h0 := R₁.setTypeIndex_maximizerFinset_eq_zero_of_forall_ne (fun i ↦ (hno i).symm)
    rw [hmax_eq (R₂.weights j), R₂.setTypeIndex_maximizerFinset_of_isIrreducible hR₂ j] at h0
    have := R₂.supply_pos j; omega
  choose toFun hto using h12; choose invFun hinv using h21
  rw [AssignmentRep.isIrreducible_def] at hR₁ hR₂
  let e : Fin R₁.numAgents ≃ Fin R₂.numAgents :=
    { toFun := toFun, invFun := invFun
      left_inv := fun i ↦ hR₁ ((hinv (toFun i)).trans (hto i))
      right_inv := fun j ↦ hR₂ ((hto (invFun j)).trans (hinv j)) }
  refine ⟨e, fun i ↦ ⟨hto i, ?_⟩⟩
  have hidx1 := R₁.setTypeIndex_maximizerFinset_of_isIrreducible hR₁ i
  have hidx2 := R₂.setTypeIndex_maximizerFinset_of_isIrreducible hR₂ (e i)
  rw [show R₂.weights (e i) = R₁.weights i from hto i, ← hmax_eq (R₁.weights i), hidx1] at hidx2
  exact_mod_cast hidx2.symm

/-- Existence and uniqueness (up to agent permutation) of an irreducible representation for every
bivariate multi-unit assignment valuation on $T_\Phi$. -/
theorem exists_unique_irreducible_representation {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsAssignmentValuation Φ f) :
    (∃ R : AssignmentRep, R.IsIrreducible ∧ (R.totalSupply : ℤ) = Φ ∧
      ∀ x ∈ triangleGrid Φ, f x = R.valuation x) ∧
    ∀ R₁ R₂ : AssignmentRep, R₁.IsIrreducible → R₂.IsIrreducible →
      (R₁.totalSupply : ℤ) = Φ → (R₂.totalSupply : ℤ) = Φ →
      (∀ x ∈ triangleGrid Φ, f x = R₁.valuation x) →
      (∀ x ∈ triangleGrid Φ, f x = R₂.valuation x) →
      ∃ e : Fin R₁.numAgents ≃ Fin R₂.numAgents,
        ∀ i : Fin R₁.numAgents,
          R₂.weights (e i) = R₁.weights i ∧ R₂.supply (e i) = R₁.supply i := by
  refine ⟨?_, fun _ _ h1 h2 hΦ1 hΦ2 hf1 hf2 ↦
    unique_irreducible_representation h1 h2 hΦ1 hΦ2 hf1 hf2⟩
  rw [isAssignmentValuation_def] at hf
  obtain ⟨R, hΦ, hval⟩ := hf
  obtain ⟨R', hR'irr, hR'tot, hR'val⟩ := R.exists_irreducible_rep
  exact ⟨R', hR'irr, by rw [hR'tot, hΦ], fun x hx ↦ by rw [hval x hx, ← hR'val x (hΦ.symm ▸ hx)]⟩

end Papers.arxiv_2406_06152
