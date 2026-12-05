module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Tetenov, Dmitry Drozdov, "On the
   intersection of fractal cubes", arXiv:2410.03388, https://arxiv.org/abs/2410.03388. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03388.FaceSectionsRefinement

/-!
# Intersection Graph-Directed System and Structure Graph (Section 3.1–3.2)

This module formalizes Subsections 3.1–3.2 (and 3.2 bis / self-intersection symmetry) of
Tetenov and Drozdov (`arXiv:2410.03388`):
1. Proposition `falfa`, Remarks `galfa` and `qbma`: face representation of $F_{\bm{\alpha}}$ and
   self-similar invariance $Q_{\bm{\alpha}} = T_{\bm{\alpha}\bm{\alpha}}(Q_{\bm{\alpha}})
   \subseteq F_{\bm{\alpha}}$.
2. Theorem `IFC` (equations `perall` and `Gab`):
   $F_{\bm{\alpha}} = \bigcup_{\bm{\beta} \sqsupseteq \bm{\alpha}}
   T_{\bm{\alpha}\bm{\beta}}(F_{\bm{\beta}})$.
3. Structure graph $\Gamma_\Sigma$ ($3^k$ potential vertices, $5^k$ potential edges),
   empty-operator equation `Tempty`, Lemma 8 (emptiness criterion), reachability properties,
   and self-intersection symmetry ($F_{-\bm{\alpha}} = F_{\bm{\alpha}} - \bm{\alpha}$).
-/

open Set Metric

namespace Papers.arxiv_2410_03388

public section

/-! ### Subsection 3.1: The Sets $F_{\bm{\alpha}}$ and Related Digit Sets -/

theorem translate_fractalCube {k n : ℕ} (hn : 2 ≤ n) (D : Finset (Fin k → ℤ))
    (v : Fin k → ℤ) :
    (· + toEuc v) '' fractalCube n D =
      fractalCube n (D.image fun d ↦ d + ((n : ℤ) - 1) • v) := by
  classical
  by_cases hD : D.Nonempty
  · have hcomp : IsCompact ((· + toEuc v) '' fractalCube n D) :=
      (isCompact_fractalCube D).image (continuous_id.add continuous_const)
    have hne : (D.image fun d ↦ d + ((n : ℤ) - 1) • v).Nonempty →
        ((· + toEuc v) '' fractalCube n D).Nonempty :=
      fun _ ↦ ((fractalCube_nonempty_iff hn).mpr hD).image _
    refine eq_fractalCube_of_isCompact_fixed hn hcomp hne ?_
    conv_lhs => rw [fractalCube_eq_biUnion hn D]
    ext y
    simp only [mem_image, mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨x, ⟨d, hd, z, hz, rfl⟩, rfl⟩
      refine ⟨d + ((n : ℤ) - 1) • v, ⟨d, hd, rfl⟩, z + toEuc v, ⟨z, hz, rfl⟩, ?_⟩
      ext i
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [digitSim_apply, PiLp.add_apply, PiLp.smul_apply, toEuc_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    · rintro ⟨_, ⟨d, hd, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨digitSim n d z, ⟨d, hd, z, hz, rfl⟩, ?_⟩
      ext i
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp only [digitSim_apply, PiLp.add_apply, PiLp.smul_apply, toEuc_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
    subst hDe
    simp [fractalCube_empty]

theorem interSet_eq_inter_faceCube {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) (α : FaceCode k) :
    interSet n D₁ D₂ α =
      (fractalCube n D₁ ∩ faceCube α) ∩
        ((· + α.toVec) '' (fractalCube n D₂ ∩ faceCube (-α))) := by
  ext x
  simp only [mem_interSet_iff, mem_inter_iff, mem_image]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    have hxP₁ : x ∈ unitCube k := fractalCube_subset_unitCube hn hD₁ hx₁
    have hxP₂ : x - α.toVec ∈ unitCube k := fractalCube_subset_unitCube hn hD₂ hx₂
    have hx_inter : x ∈ unitCube k ∩ ((· + α.toVec) '' unitCube k) :=
      ⟨hxP₁, x - α.toVec, hxP₂, sub_add_cancel x _⟩
    rw [unitCube_inter_add_eq_faceCube α] at hx_inter
    have hx_neg : x - α.toVec ∈ faceCube (-α) := by
      rw [← faceCube_neg_add α] at hx_inter
      rcases hx_inter with ⟨y, hy, hy_eq⟩
      have hy_sub : y = x - α.toVec := eq_sub_of_add_eq hy_eq
      exact hy_sub ▸ hy
    exact ⟨⟨hx₁, hx_inter⟩, x - α.toVec, ⟨hx₂, hx_neg⟩, sub_add_cancel x _⟩
  · rintro ⟨⟨hx₁, _⟩, y, ⟨hy₂, _⟩, rfl⟩
    exact ⟨hx₁, by simpa using hy₂⟩

/-- Proposition 6 (`falfa`): $F_{\bm{\alpha}} = \hat{K}_1 \cap \hat{K}_2$ where $\hat{D}_1 =
D_{1,\bm{\alpha}}$ and $\hat{D}_2 = D_{2,-\bm{\alpha}} + (n-1)\bm{\alpha}$, and for any
$\bm{\gamma} \perp \bm{\alpha}$, $F_{\bm{\alpha}+\bm{\gamma}} = \hat{K}_1 \cap (\hat{K}_2 +
\bm{\gamma})$. -/
theorem interSet_eq_faceFractal_inter {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) (α : FaceCode k) :
    let D₁' := faceDigitSet n α D₁
    let D₂' := (faceDigitSet n (-α) D₂).image fun d ↦ d + ((n : ℤ) - 1) • α.val
    interSet n D₁ D₂ α = fractalCube n D₁' ∩ fractalCube n D₂' ∧
      ∀ {γ : FaceCode k} (h : α.compl γ),
        interSet n D₁ D₂ (α.addOfCompl h) =
          fractalCube n (faceDigitSet n γ D₁') ∩
            ((· + γ.toVec) '' fractalCube n (faceDigitSet n (-γ) D₂')) := by
  classical
  intro D₁' D₂'
  have h1 : fractalCube n D₁ ∩ faceCube α = fractalCube n D₁' :=
    (fractalCube_inter_faceCube hn hD₁ α).1
  have h2 : (· + α.toVec) '' (fractalCube n D₂ ∩ faceCube (-α)) = fractalCube n D₂' := by
    rw [(fractalCube_inter_faceCube hn hD₂ (-α)).1]
    exact translate_fractalCube hn _ α.val
  refine ⟨?_, ?_⟩
  · rw [interSet_eq_inter_faceCube hn hD₁ hD₂ α, h1, h2]
  · intro γ hcompl
    rw [interSet_eq_inter_faceCube hn hD₁ hD₂ (α.addOfCompl hcompl),
      (fractalCube_inter_faceCube hn hD₁ (α.addOfCompl hcompl)).1,
      (fractalCube_inter_faceCube hn hD₂ (-(α.addOfCompl hcompl))).1]
    change fractalCube n (faceDigitSet n (α.addOfCompl hcompl) D₁) ∩
        ((· + toEuc (α.addOfCompl hcompl).val) ''
          fractalCube n (faceDigitSet n (-(α.addOfCompl hcompl)) D₂)) =
      fractalCube n (faceDigitSet n γ D₁') ∩
        ((· + toEuc γ.val) '' fractalCube n (faceDigitSet n (-γ) D₂'))
    rw [translate_fractalCube hn _ (α.addOfCompl hcompl).val]
    have hD1_eq : faceDigitSet n (α.addOfCompl hcompl) D₁ = faceDigitSet n γ D₁' := by
      ext d
      simp only [mem_faceDigitSet_iff, D₁', FaceCode.addOfCompl_val]
      constructor
      · rintro ⟨hdD, hdab⟩
        refine ⟨⟨hdD, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩, fun i ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩⟩
        · have h0 : γ.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_left (by simp [ha])
          exact (hdab i).1 (by simp [ha, h0])
        · have h0 : γ.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_left (by simp [ha])
          exact (hdab i).2 (by simp [ha, h0])
        · have h0 : α.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_right (by simp [hg])
          exact (hdab i).1 (by simp [h0, hg])
        · have h0 : α.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_right (by simp [hg])
          exact (hdab i).2 (by simp [h0, hg])
      · rintro ⟨⟨hdD, hdα⟩, hdγ⟩
        refine ⟨hdD, fun i ↦ ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩⟩
        · rcases FaceCode.compl_iff.mp hcompl i with ha | hg
          · simp only [ha, zero_add] at hsum; exact (hdγ i).1 hsum
          · simp only [hg, add_zero] at hsum; exact (hdα i).1 hsum
        · rcases FaceCode.compl_iff.mp hcompl i with ha | hg
          · simp only [ha, zero_add] at hsum; exact (hdγ i).2 hsum
          · simp only [hg, add_zero] at hsum; exact (hdα i).2 hsum
    have hD2_eq :
        (faceDigitSet n (-(α.addOfCompl hcompl)) D₂).image
            (fun d ↦ d + ((n : ℤ) - 1) • (α.addOfCompl hcompl).val) =
          (faceDigitSet n (-γ) D₂').image (fun d ↦ d + ((n : ℤ) - 1) • γ.val) := by
      ext d
      simp only [Finset.mem_image, mem_faceDigitSet_iff, D₂']
      constructor
      · rintro ⟨d₂, ⟨hd₂D, hd₂⟩, rfl⟩
        refine ⟨d₂ + ((n : ℤ) - 1) • α.val, ⟨⟨d₂, ⟨hd₂D, fun i ↦ ?_⟩, rfl⟩, fun i ↦ ?_⟩, ?_⟩
        · constructor <;> intro ha
          · have ha' : α.val i = -1 := by simp only [FaceCode.neg_val] at ha; omega
            have h0 : γ.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_left (by omega)
            exact (hd₂ i).1 (by simp [FaceCode.addOfCompl_val, ha', h0])
          · have ha' : α.val i = 1 := by simp only [FaceCode.neg_val] at ha; omega
            have h0 : γ.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_left (by omega)
            exact (hd₂ i).2 (by simp [FaceCode.addOfCompl_val, ha', h0])
        · constructor <;> intro hg
          · have hg' : γ.val i = -1 := by simp only [FaceCode.neg_val] at hg; omega
            have h0 : α.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_right (by omega)
            have h1 := (hd₂ i).1 (by simp [FaceCode.addOfCompl_val, h0, hg'])
            simp [h0, h1]
          · have hg' : γ.val i = 1 := by simp only [FaceCode.neg_val] at hg; omega
            have h0 : α.val i = 0 := (FaceCode.compl_iff.mp hcompl i).resolve_right (by omega)
            have h1 := (hd₂ i).2 (by simp [FaceCode.addOfCompl_val, h0, hg'])
            simp [h0, h1]
        · ext i; simp [FaceCode.addOfCompl_val]; ring
      · rintro ⟨_, ⟨⟨d₂, ⟨hd₂D, hd₂α⟩, rfl⟩, hd₂γ⟩, rfl⟩
        refine ⟨d₂, ⟨hd₂D, fun i ↦ ?_⟩, ?_⟩
        · constructor <;> intro hsum
          · rcases FaceCode.compl_iff.mp hcompl i with ha | hg
            · have hg' : (-γ).val i = 1 := by
                simp only [FaceCode.neg_val, FaceCode.addOfCompl_val, ha, zero_add] at hsum ⊢
                exact hsum
              have h1 := (hd₂γ i).1 hg'
              simp only [ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at h1
              exact h1
            · have ha' : (-α).val i = 1 := by
                simp only [FaceCode.neg_val, FaceCode.addOfCompl_val, hg, add_zero] at hsum ⊢
                exact hsum
              exact (hd₂α i).1 ha'
          · rcases FaceCode.compl_iff.mp hcompl i with ha | hg
            · have hg' : (-γ).val i = -1 := by
                simp only [FaceCode.neg_val, FaceCode.addOfCompl_val, ha, zero_add] at hsum ⊢
                exact hsum
              have h1 := (hd₂γ i).2 hg'
              simp only [ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero] at h1
              exact h1
            · have ha' : (-α).val i = -1 := by
                simp only [FaceCode.neg_val, FaceCode.addOfCompl_val, hg, add_zero] at hsum ⊢
                exact hsum
              exact (hd₂α i).2 ha'
        · ext i; simp [FaceCode.addOfCompl_val]; ring
    rw [hD1_eq, hD2_eq, ← translate_fractalCube hn _ γ.val]

/-- Remark 7 (`galfa`): $(D_{1,\bm{\alpha}}) \cap (D_{2,-\bm{\alpha}} + (n-1)\bm{\alpha}) =
G_{\bm{\alpha}}$, and at $\bm{\alpha} = 0$, $G_0 = D_1 \cap D_2$. -/
theorem faceDigitSet_inter_eq_interDigit {k n : ℕ}
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    faceDigitSet n α D₁ ∩
        ((faceDigitSet n (-α) D₂).image fun d ↦ d + ((n : ℤ) - 1) • α.val) =
      interDigit n D₁ D₂ α := by
  classical
  ext d
  simp only [Finset.mem_inter, Finset.mem_image, mem_faceDigitSet_iff, mem_interDigit_iff]
  constructor
  · rintro ⟨⟨hd₁, _⟩, d₂, ⟨hd₂, _⟩, rfl⟩
    refine ⟨hd₁, ?_⟩
    convert hd₂ using 1; ext i; simp
  · rintro ⟨hd₁, hd₂⟩
    refine ⟨⟨hd₁, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩,
        d - ((n : ℤ) - 1) • α.val, ⟨hd₂, fun i ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩,
        sub_add_cancel d _⟩
    · have h1 := (isDigitSet_iff.mp hD₁ d hd₁ i).2
      have h2 := (isDigitSet_iff.mp hD₂ (d - ((n : ℤ) - 1) • α.val) hd₂ i).1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha] at h2
      omega
    · have h1 := (isDigitSet_iff.mp hD₁ d hd₁ i).1
      have h2 := (isDigitSet_iff.mp hD₂ (d - ((n : ℤ) - 1) • α.val) hd₂ i).2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha] at h2
      omega
    · have ha' : α.val i = -1 := by have : -α.val i = 1 := ha; omega
      have h1 := (isDigitSet_iff.mp hD₁ d hd₁ i).1
      have h2 := (isDigitSet_iff.mp hD₂ (d - ((n : ℤ) - 1) • α.val) hd₂ i).2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha'] at h2 ⊢
      omega
    · have ha' : α.val i = 1 := by have : -α.val i = -1 := ha; omega
      have h1 := (isDigitSet_iff.mp hD₁ d hd₁ i).2
      have h2 := (isDigitSet_iff.mp hD₂ (d - ((n : ℤ) - 1) • α.val) hd₂ i).1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ha'] at h2 ⊢
      omega

@[simp] lemma interDigit_zero {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) :
    interDigit n D₁ D₂ 0 = D₁ ∩ D₂ := by
  have h0 : ((n : ℤ) - 1) • (0 : FaceCode k).val = 0 := by ext i; simp
  ext d
  simp [h0]

theorem isDigitSet_edgeDigit {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁)
    (α β : FaceCode k) : IsDigitSet n (edgeDigit n D₁ D₂ α β) :=
  isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD₁ d (mem_edgeDigit_iff.mp hd).1

theorem isDigitSet_interDigit {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁)
    (α : FaceCode k) : IsDigitSet n (interDigit n D₁ D₂ α) := by
  rw [interDigit_def]
  exact isDigitSet_edgeDigit (D₂ := D₂) hD₁ α α

/-- Remark 8 (`qbma`): $Q_{\bm{\alpha}} = K_{G_{\bm{\alpha}}}$ satisfies
$Q_{\bm{\alpha}} = T_{\bm{\alpha}\bm{\alpha}}(Q_{\bm{\alpha}})$ and
$Q_{\bm{\alpha}} \subseteq F_{\bm{\alpha}}$. -/
theorem fractalCube_interDigit_eq_structOp {k n : ℕ} (hn : 2 ≤ n) (D₁ D₂ : Finset (Fin k → ℤ))
    (α : FaceCode k) :
    fractalCube n (interDigit n D₁ D₂ α) =
      structOp n D₁ D₂ α α (fractalCube n (interDigit n D₁ D₂ α)) := by
  rw [structOp_apply, ← interDigit_def]
  exact fractalCube_eq_biUnion hn (interDigit n D₁ D₂ α)

theorem fractalCube_interDigit_subset_interSet {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    fractalCube n (interDigit n D₁ D₂ α) ⊆ interSet n D₁ D₂ α := by
  have hsub := (interSet_eq_faceFractal_inter hn hD₁ hD₂ α).1
  have hG := faceDigitSet_inter_eq_interDigit hD₁ hD₂ α
  rw [hsub]
  have hsub1 : interDigit n D₁ D₂ α ⊆ faceDigitSet n α D₁ := by
    rw [← hG]; exact Finset.inter_subset_left
  have hsub2 : interDigit n D₁ D₂ α ⊆
      (faceDigitSet n (-α) D₂).image fun d ↦ d + ((n : ℤ) - 1) • α.val := by
    rw [← hG]; exact Finset.inter_subset_right
  have hd1 : IsDigitSet n (faceDigitSet n α D₁) :=
    isDigitSet_iff.mpr fun d hd ↦ isDigitSet_iff.mp hD₁ d (mem_faceDigitSet_iff.mp hd).1
  have hd2 : IsDigitSet n
      ((faceDigitSet n (-α) D₂).image fun d ↦ d + ((n : ℤ) - 1) • α.val) := by
    rw [isDigitSet_iff]
    intro d hd i
    rcases Finset.mem_image.mp hd with ⟨d₂, hd₂, rfl⟩
    have hd₂' := isDigitSet_iff.mp hD₂ d₂ (mem_faceDigitSet_iff.mp hd₂).1 i
    have hd₂f := (mem_faceDigitSet_iff.mp hd₂).2 i
    rcases α.prop i with ha | ha | ha
    · have h1 := hd₂f.1 (by simp [ha]); simp [ha]; omega
    · simp [ha, hd₂']
    · have h1 := hd₂f.2 (by simp [ha]); simp [ha]; omega
  intro x hx
  exact ⟨fractalCube_mono hn hsub1 hd1 hx, fractalCube_mono hn hsub2 hd2 hx⟩

/-! ### Subsection 3.2: Theorem `IFC`, Structure Graph $\Gamma_\Sigma$, and Lemma 8 -/

theorem isCompact_interSet {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    IsCompact (interSet n D₁ D₂ α) := by
  have h2 : IsCompact ((· + α.toVec) '' fractalCube n D₂) :=
    (isCompact_fractalCube D₂).image (continuous_id.add continuous_const)
  rw [interSet_def]
  exact (isCompact_fractalCube (n := n) D₁).inter h2

/-- Theorem 7 (`IFC`, equations `perall` and `Gab`):
The family $\{F_{\bm{\alpha}} : \bm{\alpha} \in A_k\}$ satisfies the graph-directed system
$F_{\bm{\alpha}} = \bigcup_{\bm{\beta} \sqsupseteq \bm{\alpha}}
T_{\bm{\alpha}\bm{\beta}}(F_{\bm{\beta}})$. -/
theorem interSet_eq_biUnion_structOp {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interSet n D₁ D₂ α =
      ⋃ (β : FaceCode k) (_ : α ≤ β), structOp n D₁ D₂ α β (interSet n D₁ D₂ β) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  ext x
  simp only [mem_interSet_iff, mem_iUnion, exists_prop, structOp_apply, mem_image,
    mem_edgeDigit_iff]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    rw [fractalCube_eq_biUnion hn D₁] at hx₁
    rw [fractalCube_eq_biUnion hn D₂] at hx₂
    rcases mem_iUnion₂.mp hx₁ with ⟨d₁, hd₁, y₁, hy₁, hy₁_eq⟩
    rcases mem_iUnion₂.mp hx₂ with ⟨d₂, hd₂, y₂, hy₂, hy₂_eq⟩
    have hy₁P : y₁ ∈ unitCube k := fractalCube_subset_unitCube hn hD₁ hy₁
    have hy₂P : y₂ ∈ unitCube k := fractalCube_subset_unitCube hn hD₂ hy₂
    have hdiff : y₁ - y₂ = toEuc (d₂ - d₁ + (n : ℤ) • α.val) := by
      ext i
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hy₁_eq
      have h2 := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hy₂_eq
      simp only [digitSim_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
        FaceCode.toVec_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h1 h2 ⊢
      have h1' : y₁ i + (d₁ i : ℝ) = (n : ℝ) * x i := by
        have := congr_arg ((n : ℝ) * ·) h1
        rw [mul_inv_cancel_left₀ hn0.ne'] at this
        exact this
      have h2' : y₂ i + (d₂ i : ℝ) = (n : ℝ) * (x i - (α.val i : ℝ)) := by
        have := congr_arg ((n : ℝ) * ·) h2
        rw [mul_inv_cancel_left₀ hn0.ne'] at this
        exact this
      push_cast
      linarith
    have hb_prop : ∀ i : Fin k, (d₂ - d₁ + (n : ℤ) • α.val) i = -1 ∨
        (d₂ - d₁ + (n : ℤ) • α.val) i = 0 ∨ (d₂ - d₁ + (n : ℤ) • α.val) i = 1 := by
      intro i
      have hi1 := mem_unitCube_iff.mp hy₁P i
      have hi2 := mem_unitCube_iff.mp hy₂P i
      have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hdiff
      simp only [PiLp.sub_apply, toEuc_apply] at hcoord
      have hbd1 : (-1 : ℝ) ≤ ((d₂ - d₁ + (n : ℤ) • α.val) i : ℤ) := by linarith [hi1.1, hi2.2]
      have hbd2 : (((d₂ - d₁ + (n : ℤ) • α.val) i : ℤ) : ℝ) ≤ 1 := by linarith [hi1.2, hi2.1]
      have hz1 : -1 ≤ (d₂ - d₁ + (n : ℤ) • α.val) i := by exact_mod_cast hbd1
      have hz2 : (d₂ - d₁ + (n : ℤ) • α.val) i ≤ 1 := by exact_mod_cast hbd2
      omega
    let β : FaceCode k := ⟨d₂ - d₁ + (n : ℤ) • α.val, hb_prop⟩
    have hαβ : α ≤ β := by
      rw [FaceCode.le_iff]
      intro i hai
      have hd₁i := isDigitSet_iff.mp hD₁ d₁ hd₁ i
      have hd₂i := isDigitSet_iff.mp hD₂ d₂ hd₂ i
      have hb : β.val i = -1 ∨ β.val i = 0 ∨ β.val i = 1 := β.prop i
      have hβval : β.val i = d₂ i - d₁ i + (n : ℤ) * α.val i := rfl
      rcases α.prop i with ha | ha | ha
      · rw [ha] at hβval ⊢; omega
      · exact absurd ha hai
      · rw [ha] at hβval ⊢; omega
    refine ⟨β, hαβ, d₁, ⟨hd₁, ?_⟩, y₁, ⟨hy₁, ?_⟩, hy₁_eq⟩
    · have hd2_eq : d₁ - (n : ℤ) • α.val + β.val = d₂ := by
        ext i; simp [β]
      rwa [hd2_eq]
    · have hy2_eq : y₁ - β.toVec = y₂ := by
        ext i
        have hcoord := congr_arg (fun z : EuclideanSpace ℝ (Fin k) ↦ z i) hdiff
        simp only [PiLp.sub_apply, FaceCode.toVec_apply, toEuc_apply, β] at hcoord ⊢
        linarith
      rwa [hy2_eq]
  · rintro ⟨β, _, g, ⟨hgD₁, hgD₂⟩, y, ⟨hy₁, hy₂⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [fractalCube_eq_biUnion hn D₁]
      exact mem_iUnion₂.mpr ⟨g, hgD₁, y, hy₁, rfl⟩
    · rw [fractalCube_eq_biUnion hn D₂]
      refine mem_iUnion₂.mpr ⟨g - (n : ℤ) • α.val + β.val, hgD₂, y - β.toVec, hy₂, ?_⟩
      ext i
      simp only [digitSim_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, toEuc_apply,
        FaceCode.toVec_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp [hn0.ne']
      ring

theorem structOp_interSet_subset {k n : ℕ} (hn : 2 ≤ n) {D₁ D₂ : Finset (Fin k → ℤ)}
    (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂) {α β : FaceCode k} (hαβ : α ≤ β) :
    structOp n D₁ D₂ α β (interSet n D₁ D₂ β) ⊆ interSet n D₁ D₂ α := by
  rw [interSet_eq_biUnion_structOp hn hD₁ hD₂ α]
  exact subset_iUnion₂ (s := fun β _ ↦ structOp n D₁ D₂ α β (interSet n D₁ D₂ β)) β hαβ

theorem card_faceCode (k : ℕ) : Fintype.card (FaceCode k) = 3 ^ k := by
  simp [Fintype.card_congr (faceCodeEquivFin3 k)]

private def fin5Left : Fin 5 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => -1
  | 4 => 1

private def fin5Right : Fin 5 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | 4 => 1

private lemma fin5Left_prop (x : Fin 5) :
    fin5Left x = -1 ∨ fin5Left x = 0 ∨ fin5Left x = 1 := by
  fin_cases x <;> simp [fin5Left]

private lemma fin5Right_prop (x : Fin 5) :
    fin5Right x = -1 ∨ fin5Right x = 0 ∨ fin5Right x = 1 := by
  fin_cases x <;> simp [fin5Right]

theorem card_faceCode_le_pairs (k : ℕ) :
    (Finset.univ.filter fun p : FaceCode k × FaceCode k ↦ p.1 ≤ p.2).card = 5 ^ k := by
  let pairToCode : (Fin k → Fin 5) → FaceCode k × FaceCode k := fun f ↦
    (⟨fun i ↦ fin5Left (f i), fun i ↦ fin5Left_prop (f i)⟩,
     ⟨fun i ↦ fin5Right (f i), fun i ↦ fin5Right_prop (f i)⟩)
  have hinj : Function.Injective pairToCode := by
    intro f g hfg
    funext i
    have h1 := congr_arg (fun p : FaceCode k × FaceCode k ↦ p.1.val i) hfg
    have h2 := congr_arg (fun p : FaceCode k × FaceCode k ↦ p.2.val i) hfg
    dsimp only [pairToCode] at h1 h2
    generalize hf : f i = x at h1 h2
    generalize hg : g i = y at h1 h2
    fin_cases x <;> fin_cases y <;> simp [fin5Left, fin5Right] at h1 h2 <;> rfl
  have heq : (Finset.univ.filter fun p : FaceCode k × FaceCode k ↦ p.1 ≤ p.2) =
      Finset.univ.map ⟨pairToCode, hinj⟩ := by
    ext ⟨α, β⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hle
      let f : Fin k → Fin 5 := fun i ↦
        if α.val i = 0 then (if β.val i = -1 then 0 else if β.val i = 0 then 1 else 2)
        else if α.val i = -1 then 3 else 4
      refine ⟨f, ?_⟩
      have h1 : (pairToCode f).1 = α := by
        ext i
        dsimp only [pairToCode, f]
        rcases α.prop i with ha | ha | ha <;> rcases β.prop i with hb | hb | hb <;>
          simp [ha, hb, fin5Left]
      have h2 : (pairToCode f).2 = β := by
        ext i
        dsimp only [pairToCode, f]
        have hi := FaceCode.le_iff.mp hle i
        rcases α.prop i with ha | ha | ha <;> rcases β.prop i with hb | hb | hb <;>
          simp [ha, hb, fin5Right] at hi ⊢
      exact Prod.ext h1 h2
    · rintro ⟨f, hfp⟩
      have h1 : α = (pairToCode f).1 := congr_arg Prod.fst hfp.symm
      have h2 : β = (pairToCode f).2 := congr_arg Prod.snd hfp.symm
      rw [h1, h2, FaceCode.le_iff]
      intro i hi
      dsimp only [pairToCode] at hi ⊢
      generalize hfx : f i = x at hi ⊢
      fin_cases x <;> simp [fin5Left, fin5Right] at hi ⊢
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

theorem structOp_eq_empty_of {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : edgeDigit n D₁ D₂ α β = ∅ ∨ interSet n D₁ D₂ β = ∅) :
    structOp n D₁ D₂ α β (interSet n D₁ D₂ β) = ∅ := by
  rcases h with hG | hF
  · simp [hG]
  · simp [hF]

lemma fixedPoint_interDigit_mem_interSet {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} {g : Fin k → ℤ} (hg : g ∈ interDigit n D₁ D₂ α) :
    ((n : ℝ) - 1)⁻¹ • toEuc g ∈ interSet n D₁ D₂ α := by
  rw [mem_interDigit_iff] at hg
  rw [mem_interSet_iff]
  refine ⟨(fixedPoint_mem_fractalCube_iff hn hD₁ (isDigitSet_iff.mp hD₁ g hg.1)).mpr hg.1, ?_⟩
  have heq : ((n : ℝ) - 1)⁻¹ • toEuc g - α.toVec =
      ((n : ℝ) - 1)⁻¹ • toEuc (g - ((n : ℤ) - 1) • α.val) := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, toEuc_apply, FaceCode.toVec_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
  rw [heq]
  exact (fixedPoint_mem_fractalCube_iff hn hD₂ (isDigitSet_iff.mp hD₂ _ hg.2)).mpr hg.2

lemma interSet_nonempty_of_chain {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    {α : FaceCode k} :
    ∀ {p : ℕ} (γ : Fin (p + 1) → FaceCode k),
      γ 0 = α →
      (∀ j : Fin p, γ j.castSucc ≤ γ j.succ) →
      (∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty) →
      (interDigit n D₁ D₂ (γ (Fin.last p))).Nonempty →
      (interSet n D₁ D₂ α).Nonempty
  | 0, γ, h0, _, _, hlast => by
    obtain ⟨g, hg⟩ := hlast
    rw [← h0]
    exact ⟨_, fixedPoint_interDigit_mem_interSet hn hD₁ hD₂ hg⟩
  | p + 1, γ, h0, hle, hG, hlast => by
    let γ' : Fin (p + 1) → FaceCode k := fun j ↦ γ j.succ
    have ih := interSet_nonempty_of_chain hn hD₁ hD₂ γ' rfl
      (fun j ↦ hle j.succ) (fun j ↦ hG j.succ) hlast
    obtain ⟨y, hy⟩ := ih
    obtain ⟨g, hg⟩ := hG 0
    have hmem : digitSim n g y ∈ structOp n D₁ D₂ (γ 0) (γ 1) (interSet n D₁ D₂ (γ 1)) := by
      rw [structOp_apply]
      exact mem_iUnion₂.mpr ⟨g, hg, y, hy, rfl⟩
    rw [← h0]
    exact ⟨digitSim n g y, structOp_interSet_subset hn hD₁ hD₂ (hle 0) hmem⟩

/-- Lemma 8 (`230823.tex:458`): $F_{\bm{\alpha}} = \emptyset$ if and only if for every
$\bm{\beta} \sqsupseteq \bm{\alpha}$ and every finite sequence
$\bm{\alpha} = \bm{\alpha}_0 \sqsubseteq \bm{\alpha}_1 \sqsubseteq \dots \sqsubseteq
\bm{\alpha}_p = \bm{\beta}$, the product
$\prod_{j=0}^{p-1} \#G_{\bm{\alpha}_j \bm{\alpha}_{j+1}} \cdot \#G_{\bm{\beta}}$ is zero. -/
theorem interSet_eq_empty_iff_chain_prod_eq_zero {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interSet n D₁ D₂ α = ∅ ↔
      ∀ (p : ℕ) (γ : Fin (p + 1) → FaceCode k),
        γ 0 = α → (∀ j : Fin p, γ j.castSucc ≤ γ j.succ) →
        (∏ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).card) *
          (interDigit n D₁ D₂ (γ (Fin.last p))).card = 0 := by
  constructor
  · intro hempty p γ h0 hle
    by_contra hne
    have hprod : ∀ j : Fin p, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).Nonempty := by
      intro j
      rw [← Finset.card_pos]
      have hj := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1 j (Finset.mem_univ j)
      omega
    have hlast : (interDigit n D₁ D₂ (γ (Fin.last p))).Nonempty := by
      rw [← Finset.card_pos]
      have hl := (mul_ne_zero_iff.mp hne).2
      omega
    obtain ⟨x, hx⟩ := interSet_nonempty_of_chain hn hD₁ hD₂ γ h0 hle hprod hlast
    rw [hempty] at hx
    exact hx
  · intro hzero
    by_contra hne
    have hne_set : (interSet n D₁ D₂ α).Nonempty := nonempty_iff_ne_empty.mpr hne
    have hstep : ∀ (u : FaceCode k), (interSet n D₁ D₂ u).Nonempty →
        ∃ v : FaceCode k, u ≤ v ∧ (edgeDigit n D₁ D₂ u v).Nonempty ∧
          (interSet n D₁ D₂ v).Nonempty := by
      intro u ⟨x, hx⟩
      rw [interSet_eq_biUnion_structOp hn hD₁ hD₂ u] at hx
      rcases mem_iUnion₂.mp hx with ⟨v, huv, hx'⟩
      rw [structOp_apply] at hx'
      rcases mem_iUnion₂.mp hx' with ⟨g, hg, y, hy, _⟩
      exact ⟨v, huv, ⟨g, hg⟩, ⟨y, hy⟩⟩
    let stepPair : ∀ (u : FaceCode k), (interSet n D₁ D₂ u).Nonempty →
        Σ' v : FaceCode k, u ≤ v ∧ (edgeDigit n D₁ D₂ u v).Nonempty ∧
          (interSet n D₁ D₂ v).Nonempty := fun u hu ↦ by
      classical
      have hex := hstep u hu
      exact ⟨hex.choose, hex.choose_spec⟩
    let seq : ℕ → {u : FaceCode k // (interSet n D₁ D₂ u).Nonempty} :=
      Nat.rec ⟨α, hne_set⟩ fun _ prev ↦
        let next := stepPair prev.1 prev.2
        ⟨next.1, next.2.2.2⟩
    have hseq_le : ∀ m : ℕ, (seq m).1 ≤ (seq (m + 1)).1 :=
      fun m ↦ (stepPair (seq m).1 (seq m).2).2.1
    have hseq_G : ∀ m : ℕ, (edgeDigit n D₁ D₂ (seq m).1 (seq (m + 1)).1).Nonempty :=
      fun m ↦ (stepPair (seq m).1 (seq m).2).2.2.1
    have hseq_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → (seq a).1 ≤ (seq b).1 := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact FaceCode.le_refl _
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact FaceCode.le_refl _
        · exact FaceCode.le_trans (ih (by omega)) (hseq_le b)
    let N := Fintype.card (FaceCode k)
    have hnotinj : ¬ Function.Injective (fun m : Fin (N + 1) ↦ (seq m.1).1) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at this
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
    have hlt_ex : ∃ i j : ℕ, i < j ∧ (seq i).1 = (seq j).1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
      · exact ⟨a.1, b.1, hlt, hab_eq⟩
      · exact ⟨b.1, a.1, hgt, hab_eq.symm⟩
    obtain ⟨a₀, b₀, hlt, hab_eq'⟩ := hlt_ex
    have hloop : (seq a₀).1 = (seq (a₀ + 1)).1 := by
      refine FaceCode.le_antisymm (hseq_le a₀) ?_
      have h1 : (seq (a₀ + 1)).1 ≤ (seq b₀).1 := hseq_mono hlt
      rwa [← hab_eq'] at h1
    let γ : Fin (a₀ + 1) → FaceCode k := fun j ↦ (seq j.1).1
    have hprod_ne :
        (∏ j : Fin a₀, (edgeDigit n D₁ D₂ (γ j.castSucc) (γ j.succ)).card) *
          (interDigit n D₁ D₂ (γ (Fin.last a₀))).card ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rw [Finset.prod_ne_zero_iff]
        intro j _
        exact (Finset.card_pos.mpr (hseq_G j.1)).ne'
      · rw [interDigit_def]
        have hG := hseq_G a₀
        rw [← hloop] at hG
        exact (Finset.card_pos.mpr hG).ne'
    exact hprod_ne (hzero a₀ γ rfl (fun j ↦ hseq_le j.1))

/-! ### Structure Graph Reachability and Decomposition Equation -/

lemma structReach_single {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (hne : α ≠ β) (hedge : structEdge n D₁ D₂ α β) :
    structReach n D₁ D₂ α β :=
  structReach_iff.mpr (Relation.TransGen.single ⟨hne, hedge⟩)

lemma structReach_trans {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β γ : FaceCode k}
    (h1 : structReach n D₁ D₂ α β) (h2 : structReach n D₁ D₂ β γ) :
    structReach n D₁ D₂ α γ :=
  structReach_iff.mpr (Relation.TransGen.trans (structReach_iff.mp h1) (structReach_iff.mp h2))

lemma structReachEq_refl {k n : ℕ} (D₁ D₂ : Finset (Fin k → ℤ)) (α : FaceCode k) :
    structReachEq n D₁ D₂ α α :=
  structReachEq_iff.mpr (Or.inl rfl)

lemma structReachEq_of_reach {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReach n D₁ D₂ α β) : structReachEq n D₁ D₂ α β :=
  structReachEq_iff.mpr (Or.inr h)

lemma structReach_of_reach_of_reachEq {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β γ : FaceCode k}
    (h1 : structReach n D₁ D₂ α β) (h2 : structReachEq n D₁ D₂ β γ) :
    structReach n D₁ D₂ α γ := by
  rcases structReachEq_iff.mp h2 with rfl | h2
  · exact h1
  · exact structReach_trans h1 h2

lemma structReach_of_reachEq_of_reach {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β γ : FaceCode k}
    (h1 : structReachEq n D₁ D₂ α β) (h2 : structReach n D₁ D₂ β γ) :
    structReach n D₁ D₂ α γ := by
  rcases structReachEq_iff.mp h1 with rfl | h1
  · exact h2
  · exact structReach_trans h1 h2

lemma structReachEq_trans {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β γ : FaceCode k}
    (h1 : structReachEq n D₁ D₂ α β) (h2 : structReachEq n D₁ D₂ β γ) :
    structReachEq n D₁ D₂ α γ := by
  rcases structReachEq_iff.mp h1 with rfl | h1
  · exact h2
  · exact structReachEq_of_reach (structReach_of_reach_of_reachEq h1 h2)

lemma structReach_strict_le {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReach n D₁ D₂ α β) : α ≤ β ∧ α ≠ β := by
  rw [structReach_iff] at h
  induction h with
  | single hab => exact ⟨(structEdge_iff.mp hab.2).1, hab.1⟩
  | tail _ hbc ih =>
    have hbc' := structEdge_iff.mp hbc.2
    refine ⟨FaceCode.le_trans ih.1 hbc'.1, fun heq ↦ ?_⟩
    subst heq
    exact hbc.1 (FaceCode.le_antisymm ih.1 hbc'.1).symm

lemma structReachEq_le {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReachEq n D₁ D₂ α β) : α ≤ β := by
  rcases structReachEq_iff.mp h with rfl | h
  · exact FaceCode.le_refl _
  · exact (structReach_strict_le h).1

lemma structReach_irrefl {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} (α : FaceCode k) :
    ¬ structReach n D₁ D₂ α α := fun h ↦
  (structReach_strict_le h).2 rfl

lemma structReach_asymm {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h1 : structReach n D₁ D₂ α β) (h2 : structReach n D₁ D₂ β α) : False :=
  structReach_irrefl α (structReach_trans h1 h2)

lemma structReach_nonempty_end {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReach n D₁ D₂ α β) : (interSet n D₁ D₂ β).Nonempty := by
  rw [structReach_iff] at h
  cases h with
  | single hab => exact (structEdge_iff.mp hab.2).2.2
  | tail _ hbc => exact (structEdge_iff.mp hbc.2).2.2

lemma structReachEq_nonempty_end {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (hα : (interSet n D₁ D₂ α).Nonempty) (h : structReachEq n D₁ D₂ α β) :
    (interSet n D₁ D₂ β).Nonempty := by
  rcases structReachEq_iff.mp h with rfl | h
  · exact hα
  · exact structReach_nonempty_end h

lemma structReach_exists_chain {k n : ℕ} {D₁ D₂ : Finset (Fin k → ℤ)} {α β : FaceCode k}
    (h : structReach n D₁ D₂ α β) :
    ∃ (p : ℕ) (_ : 1 ≤ p) (γ : Fin (p + 1) → FaceCode k),
      γ 0 = α ∧ γ (Fin.last p) = β ∧
        ∀ j : Fin p, γ j.castSucc ≠ γ j.succ ∧
          structEdge n D₁ D₂ (γ j.castSucc) (γ j.succ) := by
  rw [structReach_iff] at h
  induction h with
  | @single b hab =>
    refine ⟨1, le_rfl, ![α, b], rfl, rfl, fun j ↦ ?_⟩
    fin_cases j
    exact hab
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp, γ, h0, hlast, hstep⟩ := ih
    let γ' : Fin (p + 2) → FaceCode k := fun i ↦
      if hi : i.1 < p + 1 then γ ⟨i.1, hi⟩ else c
    refine ⟨p + 1, by omega, γ', ?_, ?_, fun j ↦ ?_⟩
    · simp only [γ', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
      exact h0
    · simp only [γ', Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    · by_cases hj : j = Fin.last p
      · subst hj
        have hleft : γ' (Fin.last p).castSucc = b := by
          dsimp only [γ', Fin.val_castSucc, Fin.val_last]
          rw [dite_eq_left (Nat.lt_succ_self p)]
          exact hlast
        have hright : γ' (Fin.last p).succ = c := by
          simp [γ']
        rw [hleft, hright]
        exact hbc
      · have hlt : j.1 < p := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h ↦ hj (Fin.ext h))
        let j0 : Fin p := ⟨j.1, hlt⟩
        have hleft : γ' j.castSucc = γ j0.castSucc := by
          dsimp only [γ', Fin.val_castSucc]
          rw [dite_eq_left j.2]
          rfl
        have hright : γ' j.succ = γ j0.succ := by
          have hlt' : j.1 + 1 < p + 1 := Nat.succ_lt_succ hlt
          dsimp only [γ', Fin.val_succ]
          rw [dite_eq_left hlt']
          rfl
        rw [hleft, hright]
        exact hstep j0

theorem interSet_eq_self_op_union_biUnion_reach {k n : ℕ} (hn : 2 ≤ n)
    {D₁ D₂ : Finset (Fin k → ℤ)} (hD₁ : IsDigitSet n D₁) (hD₂ : IsDigitSet n D₂)
    (α : FaceCode k) :
    interSet n D₁ D₂ α =
      structOp n D₁ D₂ α α (interSet n D₁ D₂ α) ∪
        ⋃ (β : FaceCode k) (_ : structReach n D₁ D₂ α β),
          structOp n D₁ D₂ α β (interSet n D₁ D₂ β) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    rw [interSet_eq_biUnion_structOp hn hD₁ hD₂ α] at hx
    rcases mem_iUnion₂.mp hx with ⟨β, hle, hx'⟩
    rcases eq_or_ne α β with rfl | hne
    · exact Or.inl hx'
    · rw [structOp_apply] at hx'
      simp only [mem_iUnion, mem_image, exists_prop] at hx'
      rcases hx' with ⟨g, hg, y, hy, rfl⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨β,
        structReach_single hne (structEdge_iff.mpr ⟨hle, ⟨g, hg⟩, ⟨y, hy⟩⟩), ?_⟩)
      rw [structOp_apply]
      exact mem_iUnion₂.mpr ⟨g, hg, ⟨y, hy, rfl⟩⟩
  · rintro x (hx | hx)
    · exact structOp_interSet_subset hn hD₁ hD₂ (FaceCode.le_refl α) hx
    · rcases mem_iUnion₂.mp hx with ⟨β, hreach, hx'⟩
      exact structOp_interSet_subset hn hD₁ hD₂ (structReach_strict_le hreach).1 hx'

/-! ### Self-Intersection Symmetry ($K_1 = K_2 = K$) -/

/-- Self-intersection symmetry (`230823.tex:588-592`): when $K_1 = K_2 = K$,
$F_0 = K$, $F_{-\bm{\alpha}} = F_{\bm{\alpha}} - \bm{\alpha}$,
$G_{-\bm{\alpha}} = G_{\bm{\alpha}} - (n-1)\bm{\alpha}$, and
$G_{-\bm{\alpha},-\bm{\beta}} = G_{\bm{\alpha}\bm{\beta}} - n\bm{\alpha} + \bm{\beta}$. -/
theorem interSet_self_zero {k n : ℕ} (D : Finset (Fin k → ℤ)) :
    interSet n D D 0 = fractalCube n D := by
  ext x
  simp

theorem interSet_self_neg {k n : ℕ} (D : Finset (Fin k → ℤ)) (α : FaceCode k) :
    interSet n D D (-α) = (· - α.toVec) '' interSet n D D α := by
  ext x
  simp only [mem_interSet_iff, mem_image]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨x + α.toVec, ⟨by simpa using hx₂, by simpa using hx₁⟩, by simp⟩
  · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ⟨by simpa using hy₂, by simpa using hy₁⟩

theorem interDigit_self_neg {k n : ℕ} (D : Finset (Fin k → ℤ)) (α : FaceCode k) :
    interDigit n D D (-α) =
      (interDigit n D D α).image fun d ↦ d - ((n : ℤ) - 1) • α.val := by
  classical
  ext d
  simp only [mem_interDigit_iff, Finset.mem_image]
  constructor
  · rintro ⟨hd₁, hd₂⟩
    refine ⟨d + ((n : ℤ) - 1) • α.val, ⟨?_, ?_⟩, by simp⟩
    · convert hd₂ using 1; ext i; simp
    · convert hd₁ using 1; ext i; simp
  · rintro ⟨d', ⟨hd₁, hd₂⟩, rfl⟩
    refine ⟨hd₂, ?_⟩
    convert hd₁ using 1; ext i; simp

theorem edgeDigit_self_neg {k n : ℕ} (D : Finset (Fin k → ℤ)) (α β : FaceCode k) :
    edgeDigit n D D (-α) (-β) =
      (edgeDigit n D D α β).image fun d ↦ d - (n : ℤ) • α.val + β.val := by
  classical
  ext d
  simp only [mem_edgeDigit_iff, Finset.mem_image]
  constructor
  · rintro ⟨hd₁, hd₂⟩
    refine ⟨d + (n : ℤ) • α.val - β.val, ⟨?_, ?_⟩, by ext i; simp; ring⟩
    · convert hd₂ using 1; ext i; simp; ring
    · convert hd₁ using 1; ext i; simp; ring
  · rintro ⟨d', ⟨hd₁, hd₂⟩, rfl⟩
    refine ⟨hd₂, ?_⟩
    convert hd₁ using 1; ext i; simp; ring

end

end Papers.arxiv_2410_03388
