module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01651.SimpleDessinStateBridge

/-!
# Type (I) Half-Disk Vertex Splitting Surgeries

Implements the Type (I) interior and boundary vertex-splitting surgeries on `ValidState m` and
proves the Type (I) normalization theorems `normalizeInt`, `normalizeTypeI`, and `normalizeBdry`
(`arXiv:2409.01651v1`, Section 3), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_01651

open Equiv Equiv.Perm Finset TauCeti

/-! ### 1. Excess Measures and Boundary-Interval Split Helper -/

private noncomputable def intVertexExcess (H : HalfDessin.{0}) (m : ℕ) (v : H.G.Vertex) : ℕ :=
  @ite _ (¬ IsBoundaryVertex H.G H.outerFace v) (Classical.propDecidable _)
    (@ite _ (H.label v = none) (Classical.propDecidable _) (H.G.vertexDegree v - 4)
      (@ite _ (H.label v = some .r) (Classical.propDecidable _) (H.G.vertexDegree v - 2)
        (H.G.vertexDegree v - 2 * m))) 0

private noncomputable def intExcess {m : ℕ} (S : ValidState m) : ℕ :=
  ∑ v : S.H.G.Vertex, intVertexExcess S.H m v

private theorem intVertexExcess_int_none (H : HalfDessin.{0}) (m : ℕ) {v : H.G.Vertex}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace v) (hL : H.label v = none) :
    intVertexExcess H m v = H.G.vertexDegree v - 4 := by
  dsimp only [intVertexExcess]; simp [hnb, hL]

private theorem intVertexExcess_int_r (H : HalfDessin.{0}) (m : ℕ) {v : H.G.Vertex}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace v) (hL : H.label v = some .r) :
    intVertexExcess H m v = H.G.vertexDegree v - 2 := by
  dsimp only [intVertexExcess]; simp [hnb, hL]

private theorem intVertexExcess_int_spec (H : HalfDessin.{0}) (m : ℕ) {v : H.G.Vertex}
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace v) (hS : H.IsSpecial v) :
    intVertexExcess H m v = H.G.vertexDegree v - 2 * m := by
  rw [HalfDessin.IsSpecial_def] at hS
  dsimp only [intVertexExcess]
  rcases hS with h | h <;> simp [hnb, h]

private noncomputable def bdryVertexExcess (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) (v : H.G.Vertex) : ℕ :=
  @ite _ (IsBoundaryVertex H.G H.outerFace v) (Classical.propDecidable _)
    (@ite _ (H.label v = none) (Classical.propDecidable _) (H.G.vertexDegree v - 3)
      (@ite _ (H.label v = some .r) (Classical.propDecidable _) (H.G.vertexDegree v - 2)
        (@ite _ (v ∉ excB) (Classical.propDecidable _) (H.G.vertexDegree v - (m + 1)) 0))) 0

private noncomputable def bdryExcess {m : ℕ} (S : ValidState m) : ℕ :=
  ∑ v : S.H.G.Vertex, bdryVertexExcess S.H S.excB m v

private theorem bdryVertexExcess_bdry_none (H : HalfDessin.{0}) (excB : Finset H.G.Vertex) (m : ℕ)
    {v : H.G.Vertex} (hb : IsBoundaryVertex H.G H.outerFace v) (hL : H.label v = none) :
    bdryVertexExcess H excB m v = H.G.vertexDegree v - 3 := by
  dsimp only [bdryVertexExcess]; simp [hb, hL]

private theorem bdryVertexExcess_bdry_r (H : HalfDessin.{0}) (excB : Finset H.G.Vertex) (m : ℕ)
    {v : H.G.Vertex} (hb : IsBoundaryVertex H.G H.outerFace v) (hL : H.label v = some .r) :
    bdryVertexExcess H excB m v = H.G.vertexDegree v - 2 := by
  dsimp only [bdryVertexExcess]; simp [hb, hL]

private theorem bdryVertexExcess_bdry_spec_notMem (H : HalfDessin.{0}) (excB : Finset H.G.Vertex)
    (m : ℕ) {v : H.G.Vertex} (hb : IsBoundaryVertex H.G H.outerFace v) (hS : H.IsSpecial v)
    (hnE : v ∉ excB) : bdryVertexExcess H excB m v = H.G.vertexDegree v - (m + 1) := by
  rw [HalfDessin.IsSpecial_def] at hS
  dsimp only [bdryVertexExcess]
  rcases hS with h | h <;> simp [hb, h, hnE]

private theorem bdryVertexExcess_map_eq (H H' : HalfDessin.{0})
    (excB : Finset H.G.Vertex) (excB' : Finset H'.G.Vertex) (m : ℕ)
    {v : H.G.Vertex} {v' : H'.G.Vertex}
    (hb : IsBoundaryVertex H'.G H'.outerFace v' ↔ IsBoundaryVertex H.G H.outerFace v)
    (hlbl : H'.label v' = H.label v) (hdeg : H'.G.vertexDegree v' = H.G.vertexDegree v)
    (hexc : v' ∈ excB' ↔ v ∈ excB) :
    bdryVertexExcess H' excB' m v' = bdryVertexExcess H excB m v := by
  classical
  dsimp only [bdryVertexExcess]
  by_cases hbv : IsBoundaryVertex H.G H.outerFace v
  · have hbv' : IsBoundaryVertex H'.G H'.outerFace v' := hb.mpr hbv
    by_cases he : v ∈ excB
    · have he' : v' ∈ excB' := hexc.mpr he
      simp [hbv, hbv', hlbl, hdeg, he, he']
    · have he' : v' ∉ excB' := fun h ↦ he (hexc.mp h)
      simp [hbv, hbv', hlbl, hdeg, he, he']
  · have hbv' : ¬ IsBoundaryVertex H'.G H'.outerFace v' := fun h ↦ hbv (hb.mp h)
    simp [hbv, hbv']

private theorem sum_triple_eq {α : Type*} [DecidableEq α] (a b c : α) (f : α → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x ∈ ({a, b, c} : Finset α), f x) = f a + f b + f c := by
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc]; ring

private theorem intVertexExcess_split_lt (H H' : HalfDessin.{0}) (m : ℕ) (hm : 0 < m)
    {u : H.G.Vertex} {u_t u_rem : H'.G.Vertex} (L : DessinLabel) (unit : ℕ)
    (hunit : unit = if L = .r then 1 else m)
    (hnb : ¬ IsBoundaryVertex H.G H.outerFace u) (hL : H.label u = some L)
    (ht_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_t) (ht_L : H'.label u_t = some L)
    (hr_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_rem) (hr_L : H'.label u_rem = some L)
    (ht_deg : H'.G.vertexDegree u_t = 2 * unit)
    (hr_deg : H'.G.vertexDegree u_rem = H.G.vertexDegree u - 2 * unit)
    (hdeg : 4 * unit ≤ H.G.vertexDegree u) :
    intVertexExcess H' m u_t + intVertexExcess H' m u_rem < intVertexExcess H m u := by
  cases L
  · have h1 : H.IsSpecial u := by rw [HalfDessin.IsSpecial_def]; exact Or.inl hL
    have h2 : H'.IsSpecial u_t := by rw [HalfDessin.IsSpecial_def]; exact Or.inl ht_L
    have h3 : H'.IsSpecial u_rem := by rw [HalfDessin.IsSpecial_def]; exact Or.inl hr_L
    have hu : unit = m := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [intVertexExcess_int_spec H m hnb h1, intVertexExcess_int_spec H' m ht_nint h2,
      intVertexExcess_int_spec H' m hr_nint h3, ht_deg, hr_deg]
    omega
  · have h1 : H.IsSpecial u := by rw [HalfDessin.IsSpecial_def]; exact Or.inr hL
    have h2 : H'.IsSpecial u_t := by rw [HalfDessin.IsSpecial_def]; exact Or.inr ht_L
    have h3 : H'.IsSpecial u_rem := by rw [HalfDessin.IsSpecial_def]; exact Or.inr hr_L
    have hu : unit = m := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [intVertexExcess_int_spec H m hnb h1, intVertexExcess_int_spec H' m ht_nint h2,
      intVertexExcess_int_spec H' m hr_nint h3, ht_deg, hr_deg]
    omega
  · have hu : unit = 1 := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [intVertexExcess_int_r H m hnb hL, intVertexExcess_int_r H' m ht_nint ht_L,
      intVertexExcess_int_r H' m hr_nint hr_L, ht_deg, hr_deg]
    omega

private theorem bdryVertexExcess_split_lt (H H' : HalfDessin.{0})
    (excB : Finset H.G.Vertex) (excB' : Finset H'.G.Vertex) (m : ℕ) (hm : 0 < m)
    {v₀ : H.G.Vertex} {u_t u_rem : H'.G.Vertex} (L : DessinLabel) (unit : ℕ)
    (hunit : unit = if L = .r then 1 else m)
    (hb : IsBoundaryVertex H.G H.outerFace v₀) (hL : H.label v₀ = some L) (hnE : v₀ ∉ excB)
    (ht_b : IsBoundaryVertex H'.G H'.outerFace u_t) (ht_L : H'.label u_t = some L)
    (ht_nE : u_t ∉ excB')
    (hr_b : IsBoundaryVertex H'.G H'.outerFace u_rem) (hr_L : H'.label u_rem = some L)
    (hr_nE : u_rem ∉ excB')
    (ht_deg : H'.G.vertexDegree u_t = unit + 1)
    (hr_deg : H'.G.vertexDegree u_rem = H.G.vertexDegree v₀ - unit)
    (hdeg : 2 * unit + 1 ≤ H.G.vertexDegree v₀) :
    bdryVertexExcess H' excB' m u_t + bdryVertexExcess H' excB' m u_rem <
      bdryVertexExcess H excB m v₀ := by
  cases L
  · have h1 : H.IsSpecial v₀ := by rw [HalfDessin.IsSpecial_def]; exact Or.inl hL
    have h2 : H'.IsSpecial u_t := by rw [HalfDessin.IsSpecial_def]; exact Or.inl ht_L
    have h3 : H'.IsSpecial u_rem := by rw [HalfDessin.IsSpecial_def]; exact Or.inl hr_L
    have hu : unit = m := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [bdryVertexExcess_bdry_spec_notMem H excB m hb h1 hnE,
      bdryVertexExcess_bdry_spec_notMem H' excB' m ht_b h2 ht_nE,
      bdryVertexExcess_bdry_spec_notMem H' excB' m hr_b h3 hr_nE, ht_deg, hr_deg]
    omega
  · have h1 : H.IsSpecial v₀ := by rw [HalfDessin.IsSpecial_def]; exact Or.inr hL
    have h2 : H'.IsSpecial u_t := by rw [HalfDessin.IsSpecial_def]; exact Or.inr ht_L
    have h3 : H'.IsSpecial u_rem := by rw [HalfDessin.IsSpecial_def]; exact Or.inr hr_L
    have hu : unit = m := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [bdryVertexExcess_bdry_spec_notMem H excB m hb h1 hnE,
      bdryVertexExcess_bdry_spec_notMem H' excB' m ht_b h2 ht_nE,
      bdryVertexExcess_bdry_spec_notMem H' excB' m hr_b h3 hr_nE, ht_deg, hr_deg]
    omega
  · have hu : unit = 1 := hunit
    rw [hu] at ht_deg hr_deg hdeg
    rw [bdryVertexExcess_bdry_r H excB m hb hL,
      bdryVertexExcess_bdry_r H' excB' m ht_b ht_L,
      bdryVertexExcess_bdry_r H' excB' m hr_b hr_L, ht_deg, hr_deg]
    omega

private theorem intSplit_mkJB {m : ℕ} (S : ValidState m) (u₀ : S.H.G.Vertex)
    (hnb : ¬ IsBoundaryVertex S.H.G S.H.outerFace u₀) (H' : HalfDessin.{0})
    (mapO : (v : S.H.G.Vertex) → v ≠ u₀ → H'.G.Vertex)
    (hinj : ∀ {v₁ v₂} (h1 : v₁ ≠ u₀) (h2 : v₂ ≠ u₀), mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂)
    (hdeg : ∀ {v} (hv : v ≠ u₀), H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v)
    (hlbl : ∀ {v} (hv : v ≠ u₀), H'.label (mapO v hv) = S.H.label v)
    (hbdry : ∀ {v} (hv : v ≠ u₀),
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v)
    (hnext : ∀ {u z} (hu : u ≠ u₀) (hz : z ≠ u₀),
      NextBoundaryRG S.H.G S.H.outerFace u z → NextBoundaryRG H'.G H'.outerFace (mapO u hu)
        (mapO z hz))
    (u_dummy : H'.G.Vertex) :
    ∃ JB' : BoundaryInterval H',
      (∀ {v} (hv : v ≠ u₀), mapO v hv ∈ JB'.verts → v ∈ S.JB.verts) ∧
      S.JB.rCount ≤ JB'.rCount ∧ S.JB.rDegSum ≤ JB'.rDegSum := by
  classical
  have hJB_ne : ∀ v ∈ S.JB.verts, v ≠ u₀ := fun v hv hc ↦ hnb (hc ▸ S.JB.all_bdry v hv)
  let mapJB (v : S.H.G.Vertex) : H'.G.Vertex := if h : v ≠ u₀ then mapO v h else u_dummy
  have hmap_ne {v : S.H.G.Vertex} (hv : v ≠ u₀) : mapJB v = mapO v hv := by simp [mapJB, hv]
  let JB' : BoundaryInterval H' :=
    { verts := S.JB.verts.map mapJB
      all_bdry := fun v' hv' ↦ by
        rcases List.mem_map.mp hv' with ⟨v, hv, rfl⟩
        rw [hmap_ne (hJB_ne v hv)]; exact (hbdry (hJB_ne v hv)).mpr (S.JB.all_bdry v hv)
      nodup := S.JB.nodup.map_on fun v₁ h1 v₂ h2 heq ↦ by
        rw [hmap_ne (hJB_ne v₁ h1), hmap_ne (hJB_ne v₂ h2)] at heq; exact hinj _ _ heq
      isChain := by
        have hch : ∀ {l : List S.H.G.Vertex}, (∀ v ∈ l, v ≠ u₀) →
            l.IsChain (NextBoundary S.H) → (l.map mapJB).IsChain (NextBoundary H') := by
          intro l hl hlc
          induction l with
          | nil => simp
          | cons a xs ih =>
            cases xs with
            | nil => simp
            | cons b ys =>
              rcases hlc with _ | _ | ⟨hab, hrest⟩
              have ha := hl a List.mem_cons_self
              have hb := hl b (List.mem_cons_of_mem a List.mem_cons_self)
              rw [List.map_cons, List.map_cons, hmap_ne ha, hmap_ne hb]
              refine .cons_cons ?_ ?_
              · rw [NextBoundary_iff_nextBoundaryRG] at hab ⊢; exact hnext ha hb hab
              · simpa [List.map_cons, hmap_ne hb] using
                  ih (fun v hv ↦ hl v (List.mem_cons_of_mem a hv)) hrest
        exact hch hJB_ne S.JB.isChain }
  have hrev {v : S.H.G.Vertex} (hv : v ≠ u₀) (hm : mapO v hv ∈ JB'.verts) : v ∈ S.JB.verts := by
    rcases List.mem_map.mp hm with ⟨w, hwJ, heq⟩
    rw [hmap_ne (hJB_ne w hwJ)] at heq; exact (hinj (hJB_ne w hwJ) hv heq) ▸ hwJ
  have hm : ∀ v ∈ S.JB.rSet, mapJB v ∈ JB'.rSet := fun v hv ↦ by
    rcases (BoundaryInterval.mem_rSet_iff S.JB v).mp hv with ⟨hvJ, hvL⟩
    refine (BoundaryInterval.mem_rSet_iff JB' _).mpr ⟨List.mem_map.mpr ⟨v, hvJ, rfl⟩, ?_⟩
    rw [hmap_ne (hJB_ne v hvJ), hlbl (hJB_ne v hvJ)]; exact hvL
  have hi : ∀ v₁ ∈ S.JB.rSet, ∀ v₂ ∈ S.JB.rSet, mapJB v₁ = mapJB v₂ → v₁ = v₂ :=
    fun v₁ h1 v₂ h2 heq ↦ by
      have h1' := ((BoundaryInterval.mem_rSet_iff S.JB v₁).mp h1).1
      have h2' := ((BoundaryInterval.mem_rSet_iff S.JB v₂).mp h2).1
      rw [hmap_ne (hJB_ne v₁ h1'), hmap_ne (hJB_ne v₂ h2')] at heq; exact hinj _ _ heq
  have hs : ∀ v' ∈ JB'.rSet, ∃ v, ∃ (_ : v ∈ S.JB.rSet), mapJB v = v' := fun v' hv' ↦ by
    rcases (BoundaryInterval.mem_rSet_iff JB' v').mp hv' with ⟨hv'J, hv'L⟩
    rcases List.mem_map.mp hv'J with ⟨v, hvJ, rfl⟩
    rw [hmap_ne (hJB_ne v hvJ), hlbl (hJB_ne v hvJ)] at hv'L
    exact ⟨v, (BoundaryInterval.mem_rSet_iff S.JB v).mpr ⟨hvJ, hv'L⟩, rfl⟩
  refine ⟨JB', hrev, ?_, ?_⟩
  · rw [BoundaryInterval.rCount_def, BoundaryInterval.rCount_def]
    exact le_of_eq (card_bij (fun v _ ↦ mapJB v) hm hi hs)
  · rw [BoundaryInterval.rDegSum_def, BoundaryInterval.rDegSum_def]
    exact le_of_eq (sum_bij (fun v _ ↦ mapJB v) hm hi hs fun v hv ↦ by
      have hvJ := ((BoundaryInterval.mem_rSet_iff S.JB v).mp hv).1
      rw [hmap_ne (hJB_ne v hvJ), hdeg (hJB_ne v hvJ)])

/-! ### 2. Type (I) Interior Surgeries -/

private theorem unlabeledIntSplitStep {m : ℕ} (S : ValidState m)
    (u : S.H.G.Vertex) (hnb : ¬ IsBoundaryVertex S.H.G S.H.outerFace u)
    (hL : S.H.label u = none) (hdeg : 4 < S.H.G.vertexDegree u) :
    ∃ S' : ValidState m, S.StepRel S' ∧ intExcess S' < intExcess S := by
  classical
  obtain ⟨⟨k, hk⟩, _⟩ := even_and_two_le_of_interior S.H hnb
  obtain ⟨d₁, hd₁⟩ := S.H.G.vertexOf_surjective u
  obtain ⟨w₀, hw₀⟩ := S.H.G.faceOf_surjective S.H.outerFace
  let M := S.H.G
  have hdeg_d1 : M.vertexDegree (M.vertexOf d₁) = M.vertexDegree u := congrArg M.vertexDegree hd₁
  have hslt : 3 < M.vertexDegree (M.vertexOf d₁) := by rw [hdeg_d1]; dsimp only [M]; omega
  let M' := splitRG M d₁ 3
  let eV := splitVertEquiv M d₁ (by decide) hslt
  let outerFace' := M'.faceOf (splitInl M d₁ 3 w₀)
  let H' := mkSplit1HalfDessin S.H d₁ (by decide) hslt (hd₁.symm ▸ hL) outerFace'
    (splitRG_int_outerFace_edgeRev_ne M S.H.outerFace S.H.outerFace_edgeRev_ne d₁
      (hd₁.symm ▸ hnb) hw₀ (by decide) hslt)
    (splitRG_int_outerFace_simple M S.H.outerFace S.H.outerFace_simple d₁
      (hd₁.symm ▸ hnb) hw₀ (by decide) hslt)
    (!S.H.isFwd d₁)
    (splitRG_int_isInnerFaceConsistent S.H.innerFaceConsistent_isFwd hw₀
      (hd₁.symm ▸ hnb) (by decide) hslt ⟨1, rfl⟩)
    (S.H.edgeType d₁)
    (fun z hz ↦ edgeType_eq_of_label_none S.H hL (hz.trans hd₁) hd₁)
    (splitRG_int_faceOf_inl_iff M S.H.outerFace d₁ hw₀ (by decide) hslt)
    (fun y _ ↦ splitRG_exists_inl_same_face M d₁ (by decide) hslt y)
  let u_t : H'.G.Vertex := eV.symm (Sum.inr true)
  let u_rem : H'.G.Vertex := eV.symm (Sum.inr false)
  let mapO (v : S.H.G.Vertex) (hv : v ≠ u) : H'.G.Vertex :=
    eV.symm (Sum.inl ⟨v, hd₁.symm ▸ hv⟩)
  have mapO_inj {v₁ v₂ : S.H.G.Vertex} (h1 : v₁ ≠ u) (h2 : v₂ ≠ u)
      (h : mapO v₁ h1 = mapO v₂ h2) : v₁ = v₂ :=
    congrArg Subtype.val (Sum.inl.inj (eV.symm.injective h))
  have mapO_deg {v : S.H.G.Vertex} (hv : v ≠ u) :
      H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v :=
    splitVertEquiv_deg_inl M d₁ (by decide) hslt _
  have mapO_lbl {v : S.H.G.Vertex} (hv : v ≠ u) : H'.label (mapO v hv) = S.H.label v :=
    split1Label_inl S.H d₁ (by decide) hslt _
  have mapO_bdry {v : S.H.G.Vertex} (hv : v ≠ u) :
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v :=
    splitRG_int_isBoundaryVertex_inl_iff M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀
      (by decide) hslt _
  have hut_ne_rem : u_t ≠ u_rem := fun h ↦ Bool.noConfusion (Sum.inr.inj (eV.symm.injective h))
  have hut_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_t :=
    splitRG_int_not_isBoundaryVertex_inr M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀ (by decide)
      hslt true
  have hurem_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_rem :=
    splitRG_int_not_isBoundaryVertex_inr M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀
      (by decide) hslt false
  have hut_lbl : H'.label u_t = none := split1Label_inr S.H d₁ (by decide) hslt true
  have hurem_lbl : H'.label u_rem = none := split1Label_inr S.H d₁ (by decide) hslt false
  have hnot_mem : ∀ {v : S.H.G.Vertex} (hv : v ≠ u),
      mapO v hv ∉ ({u_t, u_rem} : Finset H'.G.Vertex) :=
    fun hv hc ↦ by
      rcases mem_insert.mp hc with h | h
      · exact Sum.inl_ne_inr (eV.symm.injective h)
      · exact Sum.inl_ne_inr (eV.symm.injective (mem_singleton.mp h))
  have hsurj : ∀ v' ∉ ({u_t, u_rem} : Finset H'.G.Vertex),
      ∃ (v : S.H.G.Vertex) (hv : v ≠ u), mapO v hv = v' := fun v' hv' ↦ by
    rcases hx : eV v' with ⟨v, hv⟩ | b
    · exact ⟨v, hd₁ ▸ hv, eV.injective (by simp [mapO, hx])⟩
    · cases b
      · exact absurd ((eV.eq_symm_apply).mpr hx)
          (fun h ↦ hv' (h ▸ mem_insert_of_mem (mem_singleton_self _)))
      · exact absurd ((eV.eq_symm_apply).mpr hx) (fun h ↦ hv' (h ▸ mem_insert_self _ _))
  obtain ⟨JB', hJB_rev, hr_c, hr_s⟩ := intSplit_mkJB S u hnb H' mapO mapO_inj mapO_deg mapO_lbl
    mapO_bdry (fun {x z} hx hz hxz ↦ splitRG_int_nextBoundary M S.H.outerFace d₁ hw₀
      (by decide) hslt (hd₁.symm ▸ hx) (hd₁.symm ▸ hz) hxz) u_t
  let S' : ValidState m := mkSplitValidState S u H' JB' {u_t, u_rem} mapO mapO_inj hsurj mapO_deg
    mapO_lbl mapO_bdry hJB_rev
    (fun v' hv' hbv' _ ↦ by
      rcases mem_insert.mp hv' with rfl | h
      · exact absurd hbv' hut_nint
      · exact absurd ((mem_singleton.mp h) ▸ hbv') hurem_nint)
    (fun v' hv' _ hvS' ↦ by
      rw [HalfDessin.IsSpecial_def] at hvS'
      rcases mem_insert.mp hv' with rfl | h
      · rw [hut_lbl] at hvS'; simp at hvS'
      · rw [mem_singleton.mp h, hurem_lbl] at hvS'; simp at hvS')
  have hw (L' : DessinLabel) :
      halfWeightedCount S'.H S'.excB m L' = halfWeightedCount S.H S.excB m L' := by
    change halfWeightedCount H' (splitExcB S u H' mapO) m L' = halfWeightedCount S.H S.excB m L'
    refine mkSplitValidState_halfWeightedCount_eq S u H' {u_t, u_rem} mapO mapO_inj hnot_mem
      hsurj mapO_deg mapO_lbl mapO_bdry L' ?_
    rw [sum_pair hut_ne_rem,
      halfVertexWeight_of_ne H' _ m L' (by rw [hut_lbl]; simp),
      halfVertexWeight_of_ne H' _ m L' (by rw [hurem_lbl]; simp),
      halfVertexWeight_of_ne S.H S.excB m L' (by rw [hL]; simp)]
  have hex_lt : intExcess S' < intExcess S := by
    change (∑ v' : H'.G.Vertex, intVertexExcess H' m v') <
      ∑ v : S.H.G.Vertex, intVertexExcess S.H m v
    have hsum := sum_newVerts_bij_eq u ({u_t, u_rem} : Finset H'.G.Vertex) mapO mapO_inj hnot_mem
      hsurj (intVertexExcess S.H m) (intVertexExcess H' m) fun {v} hv ↦ by
        dsimp only [intVertexExcess]
        simp only [mapO_bdry hv, mapO_lbl hv, mapO_deg hv]
        split_ifs <;> rfl
    have ht_deg : H'.G.vertexDegree u_t = 4 := splitVertEquiv_deg_inr_true M d₁ (by decide) hslt
    have hr_deg : H'.G.vertexDegree u_rem = S.H.G.vertexDegree u - 2 := by
      have h1 : (splitRG M d₁ 3).vertexDegree (eV.symm (Sum.inr false)) =
          M.vertexDegree (M.vertexOf d₁) - 3 + 1 :=
        splitVertEquiv_deg_inr_false M d₁ (by decide) hslt
      rw [hdeg_d1] at h1
      change (splitRG M d₁ 3).vertexDegree (eV.symm (Sum.inr false)) = S.H.G.vertexDegree u - 2
      have h2 : M.vertexDegree u = S.H.G.vertexDegree u := rfl
      omega
    have he_u : intVertexExcess S.H m u = S.H.G.vertexDegree u - 4 :=
      intVertexExcess_int_none S.H m hnb hL
    have he_t : intVertexExcess H' m u_t = 0 := by
      rw [intVertexExcess_int_none H' m hut_nint hut_lbl, ht_deg]
    have he_r : intVertexExcess H' m u_rem = S.H.G.vertexDegree u - 6 := by
      rw [intVertexExcess_int_none H' m hurem_nint hurem_lbl, hr_deg]; omega
    have hle : intVertexExcess S.H m u ≤ ∑ v : S.H.G.Vertex, intVertexExcess S.H m v :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ u)
    rw [sum_pair hut_ne_rem, he_t, he_r] at hsum
    rw [hsum, he_u]; omega
  exact ⟨S', (ValidState.StepRel_def S S').mpr ⟨hr_c, hr_s, hw .p, hw .q⟩, hex_lt⟩

private theorem labeledIntSplitStep {m : ℕ} (S : ValidState m)
    (u : S.H.G.Vertex) (hnb : ¬ IsBoundaryVertex S.H.G S.H.outerFace u)
    (L : DessinLabel) (hL : S.H.label u = some L)
    (hdvd_u : (2 * if L = .r then 1 else m) ∣ S.H.G.vertexDegree u)
    (hdeg : (2 * if L = .r then 1 else m) < S.H.G.vertexDegree u) :
    ∃ S' : ValidState m, S.StepRel S' ∧ intExcess S' < intExcess S := by
  classical
  let unit : ℕ := if L = .r then 1 else m
  have hunit_pos : 0 < unit := by cases L <;> simp [unit, S.hm]
  obtain ⟨k, hk⟩ := hdvd_u
  change S.H.G.vertexDegree u = (2 * unit) * k at hk
  have hk2 : 2 ≤ k := by
    by_contra hc; have hlt : k ≤ 1 := by omega
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [mul_zero] at hk; have := S.H.G.vertexDegree_pos u; omega
    · rw [mul_one] at hk; exact absurd hk (by omega)
  have hdeg_ge : 4 * unit ≤ S.H.G.vertexDegree u := by rw [hk]; nlinarith
  obtain ⟨d₁, hd₁⟩ := S.H.G.vertexOf_surjective u
  obtain ⟨w₀, hw₀⟩ := S.H.G.faceOf_surjective S.H.outerFace
  let M := S.H.G
  let s₁ := 2 * unit - 1
  have hs₁_0 : 0 < s₁ := by omega
  have hdeg_d1 : M.vertexDegree (M.vertexOf d₁) = M.vertexDegree u := congrArg M.vertexDegree hd₁
  have hs₁_lt : s₁ < M.vertexDegree (M.vertexOf d₁) := by rw [hdeg_d1]; dsimp only [M]; omega
  let M₁ := splitRG M d₁ s₁
  let eV₁ := splitVertEquiv M d₁ hs₁_0 hs₁_lt
  let outerFace₁ := M₁.faceOf (splitInl M d₁ s₁ w₀)
  let u_t₁ : M₁.Vertex := eV₁.symm (Sum.inr true)
  let u_big : M₁.Vertex := eV₁.symm (Sum.inr false)
  let d₂ : M₁.D := splitInl M d₁ s₁ (M.rot⁻¹ d₁)
  have hd₂_vert : M₁.vertexOf d₂ = u_big := by
    rw [← M₁.vertexOf_rot d₂, splitRG_rot_pred_d1 M d₁ hs₁_0 hs₁_lt,
      splitRG_vertexOf_inr M d₁ hs₁_0 hs₁_lt false]
  have hubig_deg : M₁.vertexDegree u_big = M.vertexDegree u - s₁ + 1 := by
    have := splitVertEquiv_deg_inr_false M d₁ hs₁_0 hs₁_lt
    rwa [hdeg_d1] at this
  have hdeg_d2 : M₁.vertexDegree (M₁.vertexOf d₂) = M₁.vertexDegree u_big :=
    congrArg M₁.vertexDegree hd₂_vert
  have hs₂_lt : (3 : ℕ) < M₁.vertexDegree (M₁.vertexOf d₂) := by
    rw [hdeg_d2, hubig_deg]; dsimp only [M]; omega
  let M₂ := splitRG M₁ d₂ 3
  let eV₂ := splitVertEquiv M₁ d₂ (by decide) hs₂_lt
  let outerFace₂ := M₂.faceOf (splitInl M₁ d₂ 3 (splitInl M d₁ s₁ w₀))
  have hut1_ne_ubig : u_t₁ ≠ u_big := fun h ↦
    Bool.noConfusion (Sum.inr.inj (eV₁.symm.injective h))
  have hnb_big : ¬ IsBoundaryVertex M₁ outerFace₁ (M₁.vertexOf d₂) := by
    rw [hd₂_vert]
    exact splitRG_int_not_isBoundaryVertex_inr M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀
      hs₁_0 hs₁_lt false
  have hodd₁ : Odd s₁ := ⟨unit - 1, by omega⟩
  have hcons₁ := splitRG_int_isInnerFaceConsistent S.H.innerFaceConsistent_isFwd hw₀
    (hd₁.symm ▸ hnb) hs₁_0 hs₁_lt hodd₁
  have hinv_d1_vert : M.vertexOf (M.rot⁻¹ d₁) = u := by
    rw [← M.vertexOf_rot (M.rot⁻¹ d₁), Perm.inv_def, M.rot.apply_symm_apply]; exact hd₁
  have hinv_d1_fwd : S.H.isFwd (M.rot⁻¹ d₁) = !S.H.isFwd d₁ := by
    have hnb_inv : ¬ IsBoundaryVertex M S.H.outerFace (M.vertexOf (M.rot⁻¹ d₁)) :=
      hinv_d1_vert.symm ▸ hnb
    have h := isFwd_rot_of_interior S.H hnb_inv
    rw [Perm.inv_def, M.rot.apply_symm_apply] at h
    cases h1 : S.H.isFwd (M.rot⁻¹ d₁) <;> cases h2 : S.H.isFwd d₁ <;> simp_all
  have hd2_rot_eq : M₁.rot d₂ = splitInr M d₁ s₁ false :=
    splitRG_rot_pred_d1 M d₁ hs₁_0 hs₁_lt
  have hd2_rot2_eq : (M₁.rot ^ 2) d₂ = splitInl M d₁ s₁ ((M.rot ^ s₁) d₁) := by
    rw [pow_two, Perm.mul_apply, hd2_rot_eq]; exact splitRG_rot_inr_false M d₁ hs₁_0 hs₁_lt
  have hd2_mid : M₂.vertexOf (Sum.inl (Sum.inr false)) = eV₂.symm (Sum.inr true) := by
    rw [show (Sum.inl (Sum.inr false) : M₂.D) = splitInl M₁ d₂ 3 ((M₁.rot ^ 1) d₂) from by
      rw [pow_one, hd2_rot_eq], splitVertEquiv_symm_inr]
    exact ((splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 _).mpr
      (Or.inr ⟨1, by decide, rfl⟩)
  let c := L.outEdgeType (!S.H.isFwd d₁)
  let H' := mkSplit2HalfDessin S.H L d₁ hs₁_0 hs₁_lt (hd₁.symm ▸ hL) d₂ (by decide) hs₂_lt
    hd₂_vert outerFace₂
    (splitRG_int_outerFace_edgeRev_ne M₁ outerFace₁
      (splitRG_int_outerFace_edgeRev_ne M S.H.outerFace S.H.outerFace_edgeRev_ne d₁
        (hd₁.symm ▸ hnb) hw₀ hs₁_0 hs₁_lt) d₂ hnb_big rfl (by decide) hs₂_lt)
    (splitRG_int_outerFace_simple M₁ outerFace₁
      (splitRG_int_outerFace_simple M S.H.outerFace S.H.outerFace_simple d₁
        (hd₁.symm ▸ hnb) hw₀ hs₁_0 hs₁_lt) d₂ hnb_big rfl (by decide) hs₂_lt)
    (!S.H.isFwd d₁) (!splitIsFwdFun S.H.isFwd d₁ s₁ (!S.H.isFwd d₁) d₂)
    (by rw [Bool.not_not, splitIsFwdFun_inl]; exact hinv_d1_fwd)
    (splitRG_int_isInnerFaceConsistent hcons₁ rfl hnb_big (by decide) hs₂_lt ⟨1, rfl⟩)
    hd2_mid
    (fun y hy ↦ by
      rw [splitVertEquiv_symm_inr] at hy
      rcases (splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 y |>.mp hy with
          rfl | ⟨i, hi, rfl⟩
      · rfl
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [pow_zero, Perm.one_apply]
          change S.H.edgeType (M.rot⁻¹ d₁) = c
          rw [S.H.edgeType_label _ L (hinv_d1_vert.symm ▸ hL), hinv_d1_fwd]
        · rw [pow_one, hd2_rot_eq]; rfl
        · rw [hd2_rot2_eq]
          change S.H.edgeType ((M.rot ^ s₁) d₁) = c
          have hs₁_fwd : S.H.isFwd ((M.rot ^ s₁) d₁) = !S.H.isFwd d₁ := by
            rw [isFwd_pow_of_interior S.H.innerFaceConsistent_isFwd (hd₁.symm ▸ hnb) s₁]
            simp [Nat.odd_iff.mp hodd₁]
          have hs₁_v : M.vertexOf ((M.rot ^ s₁) d₁) = u :=
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨(s₁ : ℤ), by rw [zpow_natCast]⟩)).trans hd₁
          rw [S.H.edgeType_label _ L (hs₁_v.symm ▸ hL), hs₁_fwd])
    (fun x ↦ (splitRG_int_faceOf_inl_iff M₁ outerFace₁ d₂ rfl (by decide) hs₂_lt _).trans
      (splitRG_int_faceOf_inl_iff M S.H.outerFace d₁ hw₀ hs₁_0 hs₁_lt x))
    (fun y₀ _ ↦ by
      obtain ⟨y₁, hy₁f⟩ := splitRG_exists_inl_same_face M₁ d₂ (by decide) hs₂_lt y₀
      obtain ⟨x, hxf⟩ := splitRG_exists_inl_same_face M d₁ hs₁_0 hs₁_lt y₁
      exact ⟨x, ((splitRG_faceOf_inl_eq_iff M₁ d₂ (by decide) hs₂_lt _ _).mpr hxf).trans hy₁f⟩)
    (fun z₀ hzm ↦ by
      rw [splitVertEquiv_symm_inr] at hzm
      rcases (splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 _ |>.mp hzm with
          hc | ⟨i, hi, heq⟩
      · exact absurd hc Sum.inl_ne_inr
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [pow_zero, Perm.one_apply] at heq
          let d_t : M₂.D := splitInl M₁ d₂ 3 (splitInr M d₁ s₁ true)
          let d_f : M₂.D := splitInl M₁ d₂ 3 (splitInr M d₁ s₁ false)
          have hrot_1 : M₂.rot (splitInl M₁ d₂ 3 d₂) = d_f := by
            have hne1 : M₁.rot d₂ ≠ d₂ := by rw [hd2_rot_eq]; exact Sum.inr_ne_inl
            have hne2 : M₁.rot d₂ ≠ (M₁.rot ^ 3) d₂ :=
              pow_rot_ne_of_lt_deg M₁ d₂ (i := 1) (j := 3) (by omega) hs₂_lt (by omega)
            rw [splitRG_rot_inl_of_ne M₁ d₂ 3 hne1 hne2, hd2_rot_eq]
          have hfp_t : M₂.facePerm d_t = splitInl M₁ d₂ 3 d₂ := by
            have hev : M₂.edgeRev d_t = d_f := by
              dsimp only [d_t, d_f]; rw [splitRG_edgeRev_inl, splitRG_edgeRev_inr]; rfl
            rw [M₂.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, hev, Perm.inv_def,
              Equiv.symm_apply_eq]
            exact hrot_1.symm
          have hne1 : M₁.vertexOf (splitInr M d₁ s₁ true) ≠ M₁.vertexOf d₂ := by
            rw [hd₂_vert, ← splitVertEquiv_symm_inr]; exact hut1_ne_ubig
          refine ⟨d_t, by
            change M₂.faceOf d_t = M₂.faceOf (Sum.inl (Sum.inl z₀))
            rw [heq, ← hfp_t, M₂.faceOf_facePerm], ?_⟩
          dsimp only [d_t]
          rw [splitRG_vertexOf_inl_of_ne M₁ d₂ (by decide) hs₂_lt hne1]
          have h5 : M₁.vertexOf (splitInr M d₁ s₁ true) = u_t₁ :=
            splitRG_vertexOf_inr M d₁ hs₁_0 hs₁_lt true
          rw [show eV₂.symm (Sum.inl ⟨M₁.vertexOf (splitInr M d₁ s₁ true), hne1⟩) =
            eV₂.symm (Sum.inl ⟨u_t₁, hd₂_vert.symm ▸ hut1_ne_ubig⟩) from
            congrArg eV₂.symm (congrArg Sum.inl (Subtype.ext h5)), split2Label_inl_inr]
          simp
        · rw [pow_one, hd2_rot_eq] at heq; exact absurd (Sum.inl.inj heq) Sum.inl_ne_inr
        · refine ⟨Sum.inr false, ?_, ?_⟩
          · have hfp_f := (splitRG_facePerm_special M₁ d₂ (by decide) hs₂_lt).2.1
            rw [show (Sum.inl (Sum.inl z₀) : M₂.D) = splitInl M₁ d₂ 3 ((M₁.rot ^ 2) d₂) from heq,
              ← show (3 - 1 : ℕ) = 2 from rfl, ← hfp_f, M₂.faceOf_facePerm]
          · rw [show (Sum.inr false : M₂.D) = splitInr M₁ d₂ 3 false from rfl,
              splitRG_vertexOf_inr M₁ d₂ (by decide) hs₂_lt false, split2Label_inr_false]
            simp)
  obtain ⟨hut_m, hut_r, hmid_r, hmap_inj, hmap_ne, hmap_surj, hmap_deg, hdegs, _, _⟩ :=
    step2_setup d₁ hs₁_0 hs₁_lt d₂ (by decide) hs₂_lt hd₂_vert
  let u_t : H'.G.Vertex := eV₂.symm (Sum.inl ⟨u_t₁, hd₂_vert.symm ▸ hut1_ne_ubig⟩)
  let u_mid : H'.G.Vertex := eV₂.symm (Sum.inr true)
  let u_rem : H'.G.Vertex := eV₂.symm (Sum.inr false)
  let mapO (v : S.H.G.Vertex) (hv : v ≠ u) : H'.G.Vertex :=
    eV₂.symm (Sum.inl ⟨eV₁.symm (Sum.inl ⟨v, hd₁.symm ▸ hv⟩), fun hc ↦
      Sum.inl_ne_inr (eV₁.symm.injective (hc.trans hd₂_vert))⟩)
  have hmap_inj' : ∀ {v₁ v₂ : S.H.G.Vertex} (h1 : v₁ ≠ u) (h2 : v₂ ≠ u),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂ :=
    fun h1 h2 h ↦ hmap_inj (hd₁.symm ▸ h1) (hd₁.symm ▸ h2) h
  have hmap_ne' : ∀ {v : S.H.G.Vertex} (hv : v ≠ u),
      mapO v hv ≠ u_t ∧ mapO v hv ≠ u_mid ∧ mapO v hv ≠ u_rem :=
    fun hv ↦ hmap_ne (hd₁.symm ▸ hv)
  have hmap_deg' : ∀ {v : S.H.G.Vertex} (hv : v ≠ u),
      H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v :=
    fun hv ↦ hmap_deg (hd₁.symm ▸ hv)
  have mapO_lbl {v : S.H.G.Vertex} (hv : v ≠ u) : H'.label (mapO v hv) = S.H.label v :=
    split2Label_inl_inl S.H L d₁ hs₁_0 hs₁_lt d₂ (by decide) hs₂_lt _ _
  have mapO_bdry {v : S.H.G.Vertex} (hv : v ≠ u) :
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v :=
    (splitRG_int_isBoundaryVertex_inl_iff M₁ outerFace₁ d₂ hnb_big rfl (by decide) hs₂_lt _).trans
      (splitRG_int_isBoundaryVertex_inl_iff M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀
        hs₁_0 hs₁_lt _)
  have hut_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_t := fun hc ↦
    splitRG_int_not_isBoundaryVertex_inr M S.H.outerFace d₁ (hd₁.symm ▸ hnb) hw₀ hs₁_0 hs₁_lt true
      ((splitRG_int_isBoundaryVertex_inl_iff M₁ outerFace₁ d₂ hnb_big rfl (by decide) hs₂_lt _).mp
        hc)
  have humid_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_mid :=
    splitRG_int_not_isBoundaryVertex_inr M₁ outerFace₁ d₂ hnb_big rfl (by decide) hs₂_lt true
  have hurem_nint : ¬ IsBoundaryVertex H'.G H'.outerFace u_rem :=
    splitRG_int_not_isBoundaryVertex_inr M₁ outerFace₁ d₂ hnb_big rfl (by decide) hs₂_lt false
  have hut_lbl : H'.label u_t = some L :=
    split2Label_inl_inr S.H L d₁ hs₁_0 hs₁_lt d₂ (by decide) hs₂_lt _
  have humid_lbl : H'.label u_mid = none :=
    split2Label_inr_true S.H L d₁ hs₁_0 hs₁_lt d₂ (by decide) hs₂_lt
  have hurem_lbl : H'.label u_rem = some L :=
    split2Label_inr_false S.H L d₁ hs₁_0 hs₁_lt d₂ (by decide) hs₂_lt
  have hut_deg : H'.G.vertexDegree u_t = 2 * unit := by
    have h1 : H'.G.vertexDegree u_t = s₁ + 1 := hdegs.1
    omega
  have humid_deg : H'.G.vertexDegree u_mid = 4 := hdegs.2.1
  have hurem_deg : H'.G.vertexDegree u_rem = S.H.G.vertexDegree u - 2 * unit := by
    have h1 : H'.G.vertexDegree u_rem = M₁.vertexDegree (M₁.vertexOf d₂) - 3 + 1 := hdegs.2.2
    rw [hdeg_d2, hubig_deg] at h1; dsimp only [M] at h1 ⊢; omega
  let newVerts : Finset H'.G.Vertex := {u_t, u_mid, u_rem}
  have hmem_new (v' : H'.G.Vertex) :
      v' ∈ newVerts ↔ v' = u_t ∨ v' = u_mid ∨ v' = u_rem := by
    dsimp only [newVerts]; rw [mem_insert, mem_insert, mem_singleton]
  have hnot_mem : ∀ {v : S.H.G.Vertex} (hv : v ≠ u), mapO v hv ∉ newVerts := fun hv hc ↦ by
    rcases (hmem_new _).mp hc with h | h | h
    · exact (hmap_ne' hv).1 h
    · exact (hmap_ne' hv).2.1 h
    · exact (hmap_ne' hv).2.2 h
  have hsurj' : ∀ v' ∉ newVerts, ∃ (v : S.H.G.Vertex) (hv : v ≠ u), mapO v hv = v' :=
      fun v' hv' ↦ by
    have hne : v' ≠ u_t ∧ v' ≠ u_mid ∧ v' ≠ u_rem := by
      rw [hmem_new, not_or, not_or] at hv'; exact hv'
    obtain ⟨v, hv, he⟩ := hmap_surj v' hne.1 hne.2.1 hne.2.2
    exact ⟨v, hd₁ ▸ hv, he⟩
  obtain ⟨JB', hJB_rev, hr_c, hr_s⟩ := intSplit_mkJB S u hnb H' mapO hmap_inj' hmap_deg' mapO_lbl
    mapO_bdry (fun {x z} hx hz hxz ↦
      splitRG_int_nextBoundary M₁ outerFace₁ d₂ rfl (by decide) hs₂_lt _ _
        (splitRG_int_nextBoundary M S.H.outerFace d₁ hw₀ hs₁_0 hs₁_lt
          (hd₁.symm ▸ hx) (hd₁.symm ▸ hz) hxz)) u_t
  let S' : ValidState m := mkSplitValidState S u H' JB' newVerts mapO hmap_inj' hsurj' hmap_deg'
    mapO_lbl mapO_bdry hJB_rev
    (fun v' hv' hbv' _ ↦ by
      rcases (hmem_new v').mp hv' with rfl | rfl | rfl <;>
        [exact absurd hbv' hut_nint; exact absurd hbv' humid_nint; exact absurd hbv' hurem_nint])
    (fun v' hv' _ hvS' ↦ by
      rw [HalfDessin.IsSpecial_def] at hvS'
      rcases (hmem_new v').mp hv' with rfl | rfl | rfl
      · rw [hut_deg]; rw [hut_lbl] at hvS'
        have hLne : L ≠ .r := by rcases hvS' with h | h <;> cases Option.some.inj h <;> decide
        simp [unit, hLne]
      · rw [humid_lbl] at hvS'; simp at hvS'
      · rw [hurem_deg]; rw [hurem_lbl] at hvS'
        have hLne : L ≠ .r := by rcases hvS' with h | h <;> cases Option.some.inj h <;> decide
        have hu_eq : unit = m := by simp [unit, hLne]
        rw [hu_eq, hk, hu_eq]; exact ⟨k - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩)
  have hw (L' : DessinLabel) (hL' : L' = .p ∨ L' = .q) :
      halfWeightedCount S'.H S'.excB m L' = halfWeightedCount S.H S.excB m L' := by
    change halfWeightedCount H' (splitExcB S u H' mapO) m L' = halfWeightedCount S.H S.excB m L'
    refine mkSplitValidState_halfWeightedCount_eq S u H' newVerts mapO hmap_inj' hnot_mem hsurj'
      hmap_deg' mapO_lbl mapO_bdry L' ?_
    have hsum3 : (∑ v' ∈ newVerts, halfVertexWeight H' (splitExcB S u H' mapO) m L' v') =
        halfVertexWeight H' (splitExcB S u H' mapO) m L' u_t +
        halfVertexWeight H' (splitExcB S u H' mapO) m L' u_mid +
        halfVertexWeight H' (splitExcB S u H' mapO) m L' u_rem :=
      sum_triple_eq u_t u_mid u_rem _ hut_m hut_r hmid_r
    have hmid0 : halfVertexWeight H' (splitExcB S u H' mapO) m L' u_mid = 0 :=
      halfVertexWeight_of_ne H' _ m L' (by rw [humid_lbl]; simp)
    rw [hsum3, hmid0]
    by_cases hLL' : L = L'
    · subst hLL'
      rw [halfVertexWeight_int S.H S.excB m L hL hnb,
        halfVertexWeight_int H' _ m L hut_lbl hut_nint,
        halfVertexWeight_int H' _ m L hurem_lbl hurem_nint, hut_deg, hurem_deg]
      have hLne : L ≠ .r := by rcases hL' with rfl | rfl <;> decide
      have hunit : unit = m := by simp [unit, hLne]
      rw [hk, hunit, show 2 * m * k = k * (2 * m) by ring,
        Nat.mul_div_cancel _ (by have := S.hm; omega),
        Nat.div_self (by have := S.hm; omega),
        show k * (2 * m) - 2 * m = (k - 1) * (2 * m) by
          rw [Nat.mul_sub_right_distrib, one_mul],
        Nat.mul_div_cancel _ (by have := S.hm; omega)]
      omega
    · rw [halfVertexWeight_of_ne S.H S.excB m L'
          (by rw [hL]; exact fun h ↦ hLL' (Option.some.inj h)),
        halfVertexWeight_of_ne H' _ m L'
          (by rw [hut_lbl]; exact fun h ↦ hLL' (Option.some.inj h)),
        halfVertexWeight_of_ne H' _ m L'
          (by rw [hurem_lbl]; exact fun h ↦ hLL' (Option.some.inj h))]
  have hex_lt : intExcess S' < intExcess S := by
    change (∑ v' : H'.G.Vertex, intVertexExcess H' m v') <
      ∑ v : S.H.G.Vertex, intVertexExcess S.H m v
    have hsum := sum_newVerts_bij_eq u newVerts mapO hmap_inj' hnot_mem hsurj'
      (intVertexExcess S.H m) (intVertexExcess H' m) fun {v} hv ↦ by
        dsimp only [intVertexExcess]
        simp only [mapO_bdry hv, mapO_lbl hv, hmap_deg' hv]
        split_ifs <;> rfl
    have hsum3 : (∑ v' ∈ newVerts, intVertexExcess H' m v') =
        intVertexExcess H' m u_t + intVertexExcess H' m u_mid + intVertexExcess H' m u_rem :=
      sum_triple_eq u_t u_mid u_rem _ hut_m hut_r hmid_r
    have hmid0 : intVertexExcess H' m u_mid = 0 := by
      rw [intVertexExcess_int_none H' m humid_nint humid_lbl, humid_deg]
    have hle : intVertexExcess S.H m u ≤ ∑ v : S.H.G.Vertex, intVertexExcess S.H m v :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ u)
    have hlt2 := intVertexExcess_split_lt S.H H' m S.hm L unit rfl hnb hL hut_nint hut_lbl
      hurem_nint hurem_lbl hut_deg hurem_deg hdeg_ge
    rw [hsum, hsum3, hmid0]; omega
  exact ⟨S', (ValidState.StepRel_def S S').mpr ⟨hr_c, hr_s, hw .p (Or.inl rfl),
    hw .q (Or.inr rfl)⟩, hex_lt⟩

/-- Apply Type (I) interior vertex splittings until every interior vertex satisfies target degree
bounds (`IsIntNormalized`). -/
theorem normalizeInt {m : ℕ} (S : ValidState m) :
    ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' := by
  classical
  have haux : ∀ n : ℕ, ∀ S : ValidState m, intExcess S = n →
      ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hn
      by_cases hnorm : IsIntNormalized S
      · exact ⟨S, ValidState.StepRel.refl S, hnorm⟩
      · simp only [IsIntNormalized_def, not_forall, not_and_or, not_le] at hnorm
        obtain ⟨u, hnb, hu⟩ := hnorm
        have hstep : ∃ S₁ : ValidState m, S.StepRel S₁ ∧ intExcess S₁ < intExcess S := by
          rcases hu with ⟨hL, hdeg⟩ | ⟨hL, hdeg⟩ | ⟨hS, hdeg⟩
          · exact unlabeledIntSplitStep S u hnb hL hdeg
          · exact labeledIntSplitStep S u hnb .r hL
              (even_iff_two_dvd.mp (even_and_two_le_of_interior S.H hnb).1) hdeg
          · rw [HalfDessin.IsSpecial_def] at hS
            rcases hS with hp | hq
            · exact labeledIntSplitStep S u hnb .p hp (S.hdvd_int u hnb
                (by rw [HalfDessin.IsSpecial_def]; exact Or.inl hp)) hdeg
            · exact labeledIntSplitStep S u hnb .q hq (S.hdvd_int u hnb
                (by rw [HalfDessin.IsSpecial_def]; exact Or.inr hq)) hdeg
        obtain ⟨S₁, hrel₁, hlt⟩ := hstep
        obtain ⟨S', hrel₂, hnorm'⟩ := ih (intExcess S₁) (hn ▸ hlt) S₁ rfl
        exact ⟨S', hrel₁.trans hrel₂, hnorm'⟩
  exact haux (intExcess S) S rfl

/-- Alias for `normalizeInt` performing all Type (I) interior degree reductions. -/
theorem normalizeTypeI {m : ℕ} (S : ValidState m) :
    ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' :=
  normalizeInt S

/-! ### 3. Type (I) Boundary Surgeries -/

private theorem unlabeledBdrySplitStep {m : ℕ} (S : ValidState m)
    (v₀ : S.H.G.Vertex) (hv₀ : IsBoundaryVertex S.H.G S.H.outerFace v₀)
    (hL : S.H.label v₀ = none) (hdeg : 3 < S.H.G.vertexDegree v₀) :
    ∃ S' : ValidState m, S.StepRel S' ∧
      (IsIntNormalized S → IsIntNormalized S') ∧
      intCount S' = intCount S ∧ bdryExcess S' < bdryExcess S := by
  classical
  let M := S.H.G
  let w₀ := bdryDart S.H hv₀
  have hw₀ : M.faceOf w₀ = S.H.outerFace := bdryDart_faceOf S.H hv₀
  have hw₀v : M.vertexOf w₀ = v₀ := bdryDart_vertexOf S.H hv₀
  let d₁ := M.rot w₀
  have hd₁ : M.vertexOf d₁ = v₀ := (M.vertexOf_rot w₀).trans hw₀v
  have hdeg_d1 : M.vertexDegree (M.vertexOf d₁) = M.vertexDegree v₀ := congrArg M.vertexDegree hd₁
  have hslt : 2 < M.vertexDegree (M.vertexOf d₁) := by rw [hdeg_d1]; dsimp only [M]; omega
  let M' := splitRG M d₁ 2
  let eV := splitVertEquiv M d₁ (by decide) hslt
  let outerFace' := M'.faceOf (splitInr M d₁ 2 true)
  let H' := mkSplit1HalfDessin S.H d₁ (by decide) hslt (hd₁.symm ▸ hL) outerFace'
    (splitRG_bdry_outerFace_edgeRev_ne M S.H.outerFace S.H.outerFace_edgeRev_ne
      S.H.outerFace_simple hw₀ (by decide) hslt)
    (splitRG_bdry_outerFace_simple M S.H.outerFace S.H.outerFace_simple hw₀ (by decide) hslt)
    (!S.H.isFwd ((M.rot ^ 2) w₀))
    (splitRG_bdry_isInnerFaceConsistent S.H.innerFaceConsistent_isFwd
      S.H.outerFace_simple hw₀ (by decide) hslt)
    (S.H.edgeType w₀)
    (fun z hz ↦ edgeType_eq_of_label_none S.H hL (hz.trans hd₁) hw₀v)
    (splitRG_bdry_faceOf_inl_iff M S.H.outerFace hw₀ (by decide) hslt)
    (fun y hy_nf ↦ by
      rcases y with x | b
      · exact ⟨x, rfl⟩
      · cases b
        · exact ⟨M.rot d₁, ((splitRG_faceOf_inr M d₁ (by decide) hslt).2).symm⟩
        · exact absurd rfl hy_nf)
  let u_t : H'.G.Vertex := eV.symm (Sum.inr true)
  let u_rem : H'.G.Vertex := eV.symm (Sum.inr false)
  let mapO (v : S.H.G.Vertex) (hv : v ≠ v₀) : H'.G.Vertex :=
    eV.symm (Sum.inl ⟨v, hd₁.symm ▸ hv⟩)
  have mapO_inj {v₁ v₂ : S.H.G.Vertex} (h1 : v₁ ≠ v₀) (h2 : v₂ ≠ v₀)
      (h : mapO v₁ h1 = mapO v₂ h2) : v₁ = v₂ :=
    congrArg Subtype.val (Sum.inl.inj (eV.symm.injective h))
  have mapO_deg {v : S.H.G.Vertex} (hv : v ≠ v₀) :
      H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v :=
    splitVertEquiv_deg_inl M d₁ (by decide) hslt _
  have mapO_lbl {v : S.H.G.Vertex} (hv : v ≠ v₀) : H'.label (mapO v hv) = S.H.label v :=
    split1Label_inl S.H d₁ (by decide) hslt _
  have mapO_bdry {v : S.H.G.Vertex} (hv : v ≠ v₀) :
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v :=
    splitRG_bdry_isBoundaryVertex_inl_iff M S.H.outerFace S.H.outerFace_simple hw₀ (by decide)
      hslt _
  have hut_bdry : IsBoundaryVertex H'.G H'.outerFace u_t :=
    splitRG_bdry_isBoundaryVertex_inr M S.H.outerFace hw₀ (by decide) hslt true
  have hurem_bdry : IsBoundaryVertex H'.G H'.outerFace u_rem :=
    splitRG_bdry_isBoundaryVertex_inr M S.H.outerFace hw₀ (by decide) hslt false
  have hut_ne_rem : u_t ≠ u_rem := fun h ↦ Bool.noConfusion (Sum.inr.inj (eV.symm.injective h))
  have hut_lbl : H'.label u_t = none := split1Label_inr S.H d₁ (by decide) hslt true
  have hurem_lbl : H'.label u_rem = none := split1Label_inr S.H d₁ (by decide) hslt false
  have hnot_mem : ∀ {v : S.H.G.Vertex} (hv : v ≠ v₀),
      mapO v hv ∉ ({u_t, u_rem} : Finset H'.G.Vertex) := fun hv hc ↦ by
    rcases mem_insert.mp hc with h | h
    · exact Sum.inl_ne_inr (eV.symm.injective h)
    · exact Sum.inl_ne_inr (eV.symm.injective (mem_singleton.mp h))
  have hsurj : ∀ v' ∉ ({u_t, u_rem} : Finset H'.G.Vertex),
      ∃ (v : S.H.G.Vertex) (hv : v ≠ v₀), mapO v hv = v' := fun v' hv' ↦ by
    rcases hx : eV v' with ⟨v, hv⟩ | b
    · exact ⟨v, hd₁ ▸ hv, eV.injective (by simp [mapO, hx])⟩
    · cases b
      · exact absurd ((eV.eq_symm_apply).mpr hx)
          (fun h ↦ hv' (h ▸ mem_insert_of_mem (mem_singleton_self _)))
      · exact absurd ((eV.eq_symm_apply).mpr hx) (fun h ↦ hv' (h ▸ mem_insert_self _ _))
  let mapF (v : S.H.G.Vertex) : H'.G.Vertex := if h : v ≠ v₀ then mapO v h else u_t
  have hmapF_ne {v : S.H.G.Vertex} (hv : v ≠ v₀) : mapF v = mapO v hv := by simp [mapF, hv]
  let JB' : BoundaryInterval H' :=
    { verts := replacePairList v₀ u_rem u_t mapF S.JB.verts
      all_bdry := fun v' hv' ↦ by
        rcases (mem_replacePairList_iff v₀ u_rem u_t mapF S.JB.verts v').mp hv' with
            ⟨_, rfl | rfl⟩ | ⟨v, hv, hvn, rfl⟩
        · exact hurem_bdry
        · exact hut_bdry
        · rw [hmapF_ne hvn]; exact (mapO_bdry hvn).mpr (S.JB.all_bdry v hv)
      nodup := replacePairList_nodup S.JB.nodup hut_ne_rem.symm
        (fun x _ hxv ↦ by
          rw [hmapF_ne hxv]
          exact ⟨fun h ↦ Sum.inl_ne_inr (eV.symm.injective h),
            fun h ↦ Sum.inl_ne_inr (eV.symm.injective h)⟩)
        (fun x _ y _ hxv hyv heq ↦ by
          rw [hmapF_ne hxv, hmapF_ne hyv] at heq; exact mapO_inj hxv hyv heq)
      isChain := replacePairList_isChain S.JB.nodup S.JB.isChain
        ((NextBoundary_iff_nextBoundaryRG H' u_rem u_t).mpr
          (splitRG_bdry_nextBoundary_false_true M w₀ (by decide) hslt))
        (fun u hne hnb ↦ by
          rw [hmapF_ne hne]
          refine (NextBoundary_iff_nextBoundaryRG H' (mapO u hne) u_rem).mpr ?_
          rw [NextBoundary_iff_nextBoundaryRG, ← hd₁] at hnb
          exact splitRG_bdry_nextBoundary_left M S.H.outerFace S.H.outerFace_simple hw₀
            (by decide) hslt (hd₁.symm ▸ hne) hnb)
        (fun z hne hnb ↦ by
          rw [hmapF_ne hne]
          refine (NextBoundary_iff_nextBoundaryRG H' u_t (mapO z hne)).mpr ?_
          rw [NextBoundary_iff_nextBoundaryRG, ← hd₁] at hnb
          exact splitRG_bdry_nextBoundary_right M S.H.outerFace S.H.outerFace_simple hw₀
            (by decide) hslt (hd₁.symm ▸ hne) hnb)
        (fun u z hu hz hnb ↦ by
          rw [hmapF_ne hu, hmapF_ne hz]
          refine (NextBoundary_iff_nextBoundaryRG H' (mapO u hu) (mapO z hz)).mpr ?_
          rw [NextBoundary_iff_nextBoundaryRG] at hnb
          exact splitRG_bdry_nextBoundary_other M S.H.outerFace hw₀ (by decide) hslt
            (hd₁.symm ▸ hu) (hd₁.symm ▸ hz) hnb) }
  let S' : ValidState m := mkSplitValidState S v₀ H' JB' {u_t, u_rem} mapO mapO_inj hsurj
    mapO_deg mapO_lbl mapO_bdry
    (fun {v} hv hmJ ↦ by
      rcases (mem_replacePairList_iff v₀ u_rem u_t mapF S.JB.verts _).mp hmJ with
          ⟨_, h | h⟩ | ⟨w, hwJ, hwn, heq⟩
      · exact absurd h (fun h ↦ Sum.inl_ne_inr (eV.symm.injective h))
      · exact absurd h (fun h ↦ Sum.inl_ne_inr (eV.symm.injective h))
      · rw [hmapF_ne hwn] at heq; exact (mapO_inj hwn hv heq) ▸ hwJ)
    (fun v' hv' _ hvS' ↦ by
      rw [HalfDessin.IsSpecial_def] at hvS'
      rcases mem_insert.mp hv' with rfl | h
      · rw [hut_lbl] at hvS'; simp at hvS'
      · rw [mem_singleton.mp h, hurem_lbl] at hvS'; simp at hvS')
    (fun v' hv' hnb' _ ↦ by
      rcases mem_insert.mp hv' with rfl | h
      · exact absurd hut_bdry hnb'
      · exact absurd ((mem_singleton.mp h) ▸ hurem_bdry) hnb')
  have hr_eq : S.JB.rCount ≤ JB'.rCount ∧ S.JB.rDegSum ≤ JB'.rDegSum := by
    have hm : ∀ v ∈ S.JB.rSet, mapF v ∈ JB'.rSet := fun v hv ↦ by
      rcases (BoundaryInterval.mem_rSet_iff S.JB v).mp hv with ⟨hvJ, hvL⟩
      have hvn : v ≠ v₀ := fun hc ↦ by rw [hc, hL] at hvL; simp at hvL
      refine (BoundaryInterval.mem_rSet_iff JB' _).mpr
        ⟨(mem_replacePairList_iff v₀ u_rem u_t mapF S.JB.verts _).mpr
          (Or.inr ⟨v, hvJ, hvn, rfl⟩), ?_⟩
      rw [hmapF_ne hvn, mapO_lbl hvn]; exact hvL
    have hi : ∀ v₁ ∈ S.JB.rSet, ∀ v₂ ∈ S.JB.rSet, mapF v₁ = mapF v₂ → v₁ = v₂ :=
      fun v₁ h1 v₂ h2 heq ↦ by
        rcases (BoundaryInterval.mem_rSet_iff S.JB v₁).mp h1 with ⟨_, h1L⟩
        rcases (BoundaryInterval.mem_rSet_iff S.JB v₂).mp h2 with ⟨_, h2L⟩
        have h1n : v₁ ≠ v₀ := fun hc ↦ by rw [hc, hL] at h1L; simp at h1L
        have h2n : v₂ ≠ v₀ := fun hc ↦ by rw [hc, hL] at h2L; simp at h2L
        rw [hmapF_ne h1n, hmapF_ne h2n] at heq; exact mapO_inj h1n h2n heq
    have hs : ∀ v' ∈ JB'.rSet, ∃ v, ∃ (_ : v ∈ S.JB.rSet), mapF v = v' := fun v' hv' ↦ by
      rcases (BoundaryInterval.mem_rSet_iff JB' v').mp hv' with ⟨hv'J, hv'L⟩
      rcases (mem_replacePairList_iff v₀ u_rem u_t mapF S.JB.verts v').mp hv'J with
          ⟨_, rfl | rfl⟩ | ⟨v, hvJ, hvn, rfl⟩
      · rw [hurem_lbl] at hv'L; simp at hv'L
      · rw [hut_lbl] at hv'L; simp at hv'L
      · rw [hmapF_ne hvn, mapO_lbl hvn] at hv'L
        exact ⟨v, (BoundaryInterval.mem_rSet_iff S.JB v).mpr ⟨hvJ, hv'L⟩, rfl⟩
    rw [BoundaryInterval.rCount_def, BoundaryInterval.rCount_def,
      BoundaryInterval.rDegSum_def, BoundaryInterval.rDegSum_def]
    refine ⟨le_of_eq (card_bij (fun v _ ↦ mapF v) hm hi hs),
      le_of_eq (sum_bij (fun v _ ↦ mapF v) hm hi hs fun v hv ↦ by
        have hvL := ((BoundaryInterval.mem_rSet_iff S.JB v).mp hv).2
        have hvn : v ≠ v₀ := fun hc ↦ by rw [hc, hL] at hvL; simp at hvL
        rw [hmapF_ne hvn, mapO_deg hvn])⟩
  have hw (L' : DessinLabel) :
      halfWeightedCount S'.H S'.excB m L' = halfWeightedCount S.H S.excB m L' := by
    change halfWeightedCount H' (splitExcB S v₀ H' mapO) m L' = halfWeightedCount S.H S.excB m L'
    refine mkSplitValidState_halfWeightedCount_eq S v₀ H' {u_t, u_rem} mapO mapO_inj hnot_mem
      hsurj mapO_deg mapO_lbl mapO_bdry L' ?_
    rw [sum_pair hut_ne_rem,
      halfVertexWeight_of_ne H' _ m L' (by rw [hut_lbl]; simp),
      halfVertexWeight_of_ne H' _ m L' (by rw [hurem_lbl]; simp),
      halfVertexWeight_of_ne S.H S.excB m L' (by rw [hL]; simp)]
  have hint_both' := mkSplitValidState_bdry_int_inv S S' v₀ H' rfl {u_t, u_rem} mapO mapO_inj
    hsurj mapO_deg mapO_lbl mapO_bdry hv₀ fun v' hv' ↦ by
      rcases mem_insert.mp hv' with rfl | h
      · exact hut_bdry
      · exact (mem_singleton.mp h) ▸ hurem_bdry
  have hex_lt : bdryExcess S' < bdryExcess S := by
    change (∑ v' : H'.G.Vertex, bdryVertexExcess H' (splitExcB S v₀ H' mapO) m v') <
      ∑ v : S.H.G.Vertex, bdryVertexExcess S.H S.excB m v
    have hexc_iff {v : S.H.G.Vertex} (hv : v ≠ v₀) :
        mapO v hv ∈ splitExcB S v₀ H' mapO ↔ v ∈ S.excB :=
      mem_splitExcB_mapO S H' mapO mapO_inj hv
    have hsum := sum_newVerts_bij_eq v₀ ({u_t, u_rem} : Finset H'.G.Vertex) mapO mapO_inj hnot_mem
      hsurj (bdryVertexExcess S.H S.excB m) (bdryVertexExcess H' (splitExcB S v₀ H' mapO) m)
      fun {v} hv ↦ by
        dsimp only [bdryVertexExcess]
        simp only [mapO_bdry hv, mapO_lbl hv, mapO_deg hv, hexc_iff hv]
        split_ifs <;> rfl
    have ht_deg : H'.G.vertexDegree u_t = 3 := splitVertEquiv_deg_inr_true M d₁ (by decide) hslt
    have hr_deg : H'.G.vertexDegree u_rem = S.H.G.vertexDegree v₀ - 1 := by
      have h1 : (splitRG M d₁ 2).vertexDegree (eV.symm (Sum.inr false)) =
          M.vertexDegree (M.vertexOf d₁) - 2 + 1 :=
        splitVertEquiv_deg_inr_false M d₁ (by decide) hslt
      rw [hdeg_d1] at h1
      change (splitRG M d₁ 2).vertexDegree (eV.symm (Sum.inr false)) = S.H.G.vertexDegree v₀ - 1
      have h2 : M.vertexDegree v₀ = S.H.G.vertexDegree v₀ := rfl
      omega
    have he_v : bdryVertexExcess S.H S.excB m v₀ = S.H.G.vertexDegree v₀ - 3 :=
      bdryVertexExcess_bdry_none S.H S.excB m hv₀ hL
    have he_t : bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_t = 0 := by
      rw [bdryVertexExcess_bdry_none H' _ m hut_bdry hut_lbl, ht_deg]
    have he_r : bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_rem =
        S.H.G.vertexDegree v₀ - 4 := by
      rw [bdryVertexExcess_bdry_none H' _ m hurem_bdry hurem_lbl, hr_deg]; omega
    have hle : bdryVertexExcess S.H S.excB m v₀ ≤
        ∑ v : S.H.G.Vertex, bdryVertexExcess S.H S.excB m v :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v₀)
    rw [sum_pair hut_ne_rem, he_t, he_r] at hsum
    rw [hsum, he_v]; omega
  exact ⟨S', (ValidState.StepRel_def S S').mpr ⟨hr_eq.1, hr_eq.2, hw .p, hw .q⟩,
    hint_both'.1, hint_both'.2, hex_lt⟩

private theorem labeledBdrySplitStep {m : ℕ} (S : ValidState m)
    (v₀ : S.H.G.Vertex) (hv₀ : IsBoundaryVertex S.H.G S.H.outerFace v₀)
    (L : DessinLabel) (hL : S.H.label v₀ = some L)
    (hdvd_v : (if L = .r then 1 else m) ∣ S.H.G.vertexDegree v₀ - 1)
    (hdeg : (if L = .r then 1 else m) + 1 < S.H.G.vertexDegree v₀) (hvnE : v₀ ∉ S.excB) :
    ∃ S' : ValidState m, S.StepRel S' ∧
      (IsIntNormalized S → IsIntNormalized S') ∧
      intCount S' = intCount S ∧ bdryExcess S' < bdryExcess S := by
  classical
  let unit : ℕ := if L = .r then 1 else m
  have hunit_pos : 0 < unit := by cases L <;> simp [unit, S.hm]
  obtain ⟨k, hk⟩ := hdvd_v
  change S.H.G.vertexDegree v₀ - 1 = unit * k at hk
  have hk2 : 2 ≤ k := by
    by_contra hc; have hlt : k ≤ 1 := by omega
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [mul_zero] at hk; have := two_le_vertexDegree_of_bdry S.H hv₀; omega
    · rw [mul_one] at hk; omega
  have hmul : 2 * unit ≤ unit * k := by nlinarith
  let M := S.H.G
  let w₀ := bdryDart S.H hv₀
  have hw₀ : M.faceOf w₀ = S.H.outerFace := bdryDart_faceOf S.H hv₀
  have hw₀v : M.vertexOf w₀ = v₀ := bdryDart_vertexOf S.H hv₀
  let d₁ := M.rot w₀
  have hd₁ : M.vertexOf d₁ = v₀ := (M.vertexOf_rot w₀).trans hw₀v
  have hdeg_d1 : M.vertexDegree (M.vertexOf d₁) = M.vertexDegree v₀ := congrArg M.vertexDegree hd₁
  have hs₁_lt : unit < M.vertexDegree (M.vertexOf d₁) := by rw [hdeg_d1]; dsimp only [M]; omega
  let M₁ := splitRG M d₁ unit
  let eV₁ := splitVertEquiv M d₁ hunit_pos hs₁_lt
  let outerFace₁ := M₁.faceOf (splitInr M d₁ unit true)
  let w₀₁ : M₁.D := splitInl M d₁ unit w₀
  have hw₀₁ : M₁.faceOf w₀₁ = outerFace₁ :=
    (splitRG_bdry_faceOf_inl_iff M S.H.outerFace hw₀ hunit_pos hs₁_lt w₀).mpr hw₀
  let u_t₁ : M₁.Vertex := eV₁.symm (Sum.inr true)
  let u_big : M₁.Vertex := eV₁.symm (Sum.inr false)
  have hw₀₁_vert : M₁.vertexOf w₀₁ = u_big := by
    have hrot : M₁.rot w₀₁ = splitInr M d₁ unit false := by
      have h := splitRG_rot_pred_d1 M d₁ hunit_pos hs₁_lt
      rwa [Perm.inv_def, M.rot.symm_apply_apply] at h
    rw [← M₁.vertexOf_rot w₀₁, hrot, splitRG_vertexOf_inr M d₁ hunit_pos hs₁_lt false]
  have hubig_deg : M₁.vertexDegree u_big = M.vertexDegree v₀ - unit + 1 := by
    have := splitVertEquiv_deg_inr_false M d₁ hunit_pos hs₁_lt
    rwa [hdeg_d1] at this
  let d₂ := M₁.rot w₀₁
  have hd₂_vert : M₁.vertexOf d₂ = u_big := (M₁.vertexOf_rot w₀₁).trans hw₀₁_vert
  have hdeg_d2 : M₁.vertexDegree (M₁.vertexOf d₂) = M₁.vertexDegree u_big :=
    congrArg M₁.vertexDegree hd₂_vert
  have hs₂_lt : (2 : ℕ) < M₁.vertexDegree (M₁.vertexOf d₂) := by
    rw [hdeg_d2, hubig_deg]; dsimp only [M]; omega
  let M₂ := splitRG M₁ d₂ 2
  let eV₂ := splitVertEquiv M₁ d₂ (by decide) hs₂_lt
  let outerFace₂ := M₂.faceOf (splitInr M₁ d₂ 2 true)
  have hut1_ne_ubig : u_t₁ ≠ u_big := fun h ↦
    Bool.noConfusion (Sum.inr.inj (eV₁.symm.injective h))
  have hrev₁ : ∀ d : M₁.D, M₁.faceOf d = outerFace₁ → M₁.faceOf (M₁.edgeRev d) ≠ outerFace₁ :=
    splitRG_bdry_outerFace_edgeRev_ne M S.H.outerFace S.H.outerFace_edgeRev_ne
      S.H.outerFace_simple hw₀ hunit_pos hs₁_lt
  have hsimple₁ : ∀ x₁ x₂ : M₁.D, M₁.faceOf x₁ = outerFace₁ → M₁.faceOf x₂ = outerFace₁ →
      M₁.vertexOf x₁ = M₁.vertexOf x₂ → x₁ = x₂ :=
    splitRG_bdry_outerFace_simple M S.H.outerFace S.H.outerFace_simple hw₀ hunit_pos hs₁_lt
  let w_mid := (M.rot ^ (unit + 1)) w₀
  have hunit_lt_w₀ : unit < M.vertexDegree (M.vertexOf w₀) := by rw [hw₀v]; dsimp only [M]; omega
  have hrot_succ_fwd : S.H.isFwd w_mid = !S.H.isFwd ((M.rot ^ unit) w₀) := by
    have hfp : M.facePerm (M.edgeRev w_mid) = (M.rot ^ unit) w₀ := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        show w_mid = M.rot ((M.rot ^ unit) w₀) by rw [← Perm.mul_apply, ← pow_succ'],
        Perm.inv_def, M.rot.symm_apply_apply]
    have hnf_e : M.faceOf (M.edgeRev w_mid) ≠ S.H.outerFace := by
      rw [← M.faceOf_facePerm, hfp]
      exact pow_rot_ne_of_bdry_local S.H.outerFace_simple hw₀ hunit_pos hunit_lt_w₀
    have hc := S.H.innerFaceConsistent_isFwd.2 (M.edgeRev w_mid) (by simpa using hnf_e)
    rw [hfp, S.H.innerFaceConsistent_isFwd.1] at hc
    cases h1 : S.H.isFwd w_mid <;> cases h2 : S.H.isFwd ((M.rot ^ unit) w₀) <;> simp_all
  have hcons₁ := splitRG_bdry_isInnerFaceConsistent S.H.innerFaceConsistent_isFwd
    S.H.outerFace_simple hw₀ hunit_pos hs₁_lt
  have hd2_rot_eq : d₂ = splitInr M d₁ unit false := by
    have h := splitRG_rot_pred_d1 M d₁ hunit_pos hs₁_lt
    rwa [Perm.inv_def, M.rot.symm_apply_apply] at h
  have hd2_rot2_eq : (M₁.rot ^ 2) w₀₁ = splitInl M d₁ unit w_mid := by
    rw [pow_two, Perm.mul_apply, show M₁.rot w₀₁ = d₂ from rfl, hd2_rot_eq,
      splitRG_rot_inr_false M d₁ hunit_pos hs₁_lt, show w_mid = (M.rot ^ unit) (M.rot w₀) from by
        dsimp only [w_mid]; rw [← Perm.mul_apply, ← pow_succ]]
  have hisFwd₁_mid : splitIsFwdFun S.H.isFwd d₁ unit (!S.H.isFwd ((M.rot ^ unit) w₀))
      ((M₁.rot ^ 2) w₀₁) = S.H.isFwd w_mid := by
    rw [hd2_rot2_eq]; rfl
  have hd2_mid : M₂.vertexOf (Sum.inl (Sum.inr false)) = eV₂.symm (Sum.inr true) := by
    rw [show (Sum.inl (Sum.inr false) : M₂.D) = splitInl M₁ d₂ 2 ((M₁.rot ^ 0) d₂) from by
      simp [hd2_rot_eq], splitVertEquiv_symm_inr]
    exact ((splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 _).mpr
      (Or.inr ⟨0, by decide, rfl⟩)
  let H' := mkSplit2HalfDessin S.H L d₁ hunit_pos hs₁_lt (hd₁.symm ▸ hL) d₂ (by decide) hs₂_lt
    hd₂_vert outerFace₂
    (splitRG_bdry_outerFace_edgeRev_ne M₁ outerFace₁ hrev₁ hsimple₁ hw₀₁ (by decide) hs₂_lt)
    (splitRG_bdry_outerFace_simple M₁ outerFace₁ hsimple₁ hw₀₁ (by decide) hs₂_lt)
    (!S.H.isFwd ((M.rot ^ unit) w₀))
    (!splitIsFwdFun S.H.isFwd d₁ unit (!S.H.isFwd ((M.rot ^ unit) w₀)) ((M₁.rot ^ 2) w₀₁))
    (by rw [Bool.not_not, hisFwd₁_mid, hrot_succ_fwd])
    (splitRG_bdry_isInnerFaceConsistent hcons₁ hsimple₁ hw₀₁ (by decide) hs₂_lt)
    hd2_mid
    (fun y hy ↦ by
      rw [splitVertEquiv_symm_inr] at hy
      rcases (splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 y |>.mp hy with
          rfl | ⟨i, hi, rfl⟩
      · rfl
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [pow_zero, Perm.one_apply, hd2_rot_eq]; rfl
        · rw [pow_one, show M₁.rot d₂ = (M₁.rot ^ 2) w₀₁ from by rw [pow_two, Perm.mul_apply],
            hd2_rot2_eq]
          change S.H.edgeType w_mid = L.outEdgeType (!S.H.isFwd ((M.rot ^ unit) w₀))
          rw [← hrot_succ_fwd]
          have hwmid_v : M.vertexOf w_mid = v₀ :=
            (M.vertexOf_eq_vertexOf_iff.mpr
              (SameCycle.symm ⟨((unit + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)).trans hw₀v
          exact S.H.edgeType_label w_mid L (hwmid_v.symm ▸ hL))
    (fun x ↦ (splitRG_bdry_faceOf_inl_iff M₁ outerFace₁ hw₀₁ (by decide) hs₂_lt _).trans
      (splitRG_bdry_faceOf_inl_iff M S.H.outerFace hw₀ hunit_pos hs₁_lt x))
    (fun y₀ hy₀_nf ↦ by
      have hy₁_ex : ∃ y₁ : M₁.D, M₂.faceOf (splitInl M₁ d₂ 2 y₁) = M₂.faceOf y₀ := by
        rcases y₀ with y₁ | b₂
        · exact ⟨y₁, rfl⟩
        · cases b₂
          · exact ⟨M₁.rot d₂, ((splitRG_faceOf_inr M₁ d₂ (by decide) hs₂_lt).2).symm⟩
          · exact absurd rfl hy₀_nf
      obtain ⟨y₁, hy₁f⟩ := hy₁_ex
      have hy₁_nf : M₁.faceOf y₁ ≠ outerFace₁ := fun hc ↦
        hy₀_nf (hy₁f.symm.trans ((splitRG_bdry_faceOf_inl_iff M₁ outerFace₁ hw₀₁
          (by decide) hs₂_lt y₁).mpr hc))
      have hx_ex : ∃ x : M.D, M₁.faceOf (splitInl M d₁ unit x) = M₁.faceOf y₁ := by
        rcases y₁ with x | b₁
        · exact ⟨x, rfl⟩
        · cases b₁
          · exact ⟨(M.rot ^ (unit - 1)) d₁, ((splitRG_faceOf_inr M d₁ hunit_pos hs₁_lt).2).symm⟩
          · exact absurd rfl hy₁_nf
      obtain ⟨x, hxf⟩ := hx_ex
      exact ⟨x, ((splitRG_faceOf_inl_eq_iff M₁ d₂ (by decide) hs₂_lt _ _).mpr hxf).trans hy₁f⟩)
    (fun z₀ hzm ↦ by
      rw [splitVertEquiv_symm_inr] at hzm
      rcases (splitRG_degrees_and_ne M₁ d₂ (by decide) hs₂_lt).2.2.2.1 _ |>.mp hzm with
          hc | ⟨i, hi, heq⟩
      · exact absurd hc Sum.inl_ne_inr
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [pow_zero, Perm.one_apply, hd2_rot_eq] at heq
          exact absurd (Sum.inl.inj heq) Sum.inl_ne_inr
        · refine ⟨Sum.inr false, ?_, ?_⟩
          · have hfp_f := (splitRG_facePerm_special M₁ d₂ (by decide) hs₂_lt).2.1
            rw [show (Sum.inl (Sum.inl z₀) : M₂.D) =
              splitInl M₁ d₂ 2 ((M₁.rot ^ 1) d₂) from heq,
              ← show (2 - 1 : ℕ) = 1 from rfl, ← hfp_f, M₂.faceOf_facePerm]
          · rw [show (Sum.inr false : M₂.D) = splitInr M₁ d₂ 2 false from rfl,
              splitRG_vertexOf_inr M₁ d₂ (by decide) hs₂_lt false, split2Label_inr_false]
            simp)
  obtain ⟨hut_m, hut_r, hmid_r, hmap_inj, hmap_ne, hmap_surj, hmap_deg, hdegs, _, _⟩ :=
    step2_setup d₁ hunit_pos hs₁_lt d₂ (by decide) hs₂_lt hd₂_vert
  let u_t : H'.G.Vertex := eV₂.symm (Sum.inl ⟨u_t₁, hd₂_vert.symm ▸ hut1_ne_ubig⟩)
  let u_mid : H'.G.Vertex := eV₂.symm (Sum.inr true)
  let u_rem : H'.G.Vertex := eV₂.symm (Sum.inr false)
  let mapO (v : S.H.G.Vertex) (hv : v ≠ v₀) : H'.G.Vertex :=
    eV₂.symm (Sum.inl ⟨eV₁.symm (Sum.inl ⟨v, hd₁.symm ▸ hv⟩), fun hc ↦
      Sum.inl_ne_inr (eV₁.symm.injective (hc.trans hd₂_vert))⟩)
  have hmap_inj' : ∀ {v₁ v₂ : S.H.G.Vertex} (h1 : v₁ ≠ v₀) (h2 : v₂ ≠ v₀),
      mapO v₁ h1 = mapO v₂ h2 → v₁ = v₂ :=
    fun h1 h2 h ↦ hmap_inj (hd₁.symm ▸ h1) (hd₁.symm ▸ h2) h
  have hmap_ne' : ∀ {v : S.H.G.Vertex} (hv : v ≠ v₀),
      mapO v hv ≠ u_t ∧ mapO v hv ≠ u_mid ∧ mapO v hv ≠ u_rem :=
    fun hv ↦ hmap_ne (hd₁.symm ▸ hv)
  have hmap_deg' : ∀ {v : S.H.G.Vertex} (hv : v ≠ v₀),
      H'.G.vertexDegree (mapO v hv) = S.H.G.vertexDegree v :=
    fun hv ↦ hmap_deg (hd₁.symm ▸ hv)
  have mapO_lbl {v : S.H.G.Vertex} (hv : v ≠ v₀) : H'.label (mapO v hv) = S.H.label v :=
    split2Label_inl_inl S.H L d₁ hunit_pos hs₁_lt d₂ (by decide) hs₂_lt _ _
  have mapO_bdry {v : S.H.G.Vertex} (hv : v ≠ v₀) :
      IsBoundaryVertex H'.G H'.outerFace (mapO v hv) ↔ IsBoundaryVertex S.H.G S.H.outerFace v :=
    (splitRG_bdry_isBoundaryVertex_inl_iff M₁ outerFace₁ hsimple₁ hw₀₁ (by decide) hs₂_lt _).trans
      (splitRG_bdry_isBoundaryVertex_inl_iff M S.H.outerFace S.H.outerFace_simple hw₀
        hunit_pos hs₁_lt _)
  have hut_bdry : IsBoundaryVertex H'.G H'.outerFace u_t :=
    (splitRG_bdry_isBoundaryVertex_inl_iff M₁ outerFace₁ hsimple₁ hw₀₁ (by decide) hs₂_lt
      ⟨u_t₁, hd₂_vert.symm ▸ hut1_ne_ubig⟩).mpr
      (splitRG_bdry_isBoundaryVertex_inr M S.H.outerFace hw₀ hunit_pos hs₁_lt true)
  have humid_bdry : IsBoundaryVertex H'.G H'.outerFace u_mid :=
    splitRG_bdry_isBoundaryVertex_inr M₁ outerFace₁ hw₀₁ (by decide) hs₂_lt true
  have hurem_bdry : IsBoundaryVertex H'.G H'.outerFace u_rem :=
    splitRG_bdry_isBoundaryVertex_inr M₁ outerFace₁ hw₀₁ (by decide) hs₂_lt false
  have hut_lbl : H'.label u_t = some L :=
    split2Label_inl_inr S.H L d₁ hunit_pos hs₁_lt d₂ (by decide) hs₂_lt _
  have humid_lbl : H'.label u_mid = none :=
    split2Label_inr_true S.H L d₁ hunit_pos hs₁_lt d₂ (by decide) hs₂_lt
  have hurem_lbl : H'.label u_rem = some L :=
    split2Label_inr_false S.H L d₁ hunit_pos hs₁_lt d₂ (by decide) hs₂_lt
  have hut_deg : H'.G.vertexDegree u_t = unit + 1 := hdegs.1
  have humid_deg : H'.G.vertexDegree u_mid = 3 := hdegs.2.1
  have hurem_deg : H'.G.vertexDegree u_rem = S.H.G.vertexDegree v₀ - unit := by
    have h1 : H'.G.vertexDegree u_rem = M₁.vertexDegree (M₁.vertexOf d₂) - 2 + 1 := hdegs.2.2
    rw [hdeg_d2, hubig_deg] at h1; dsimp only [M] at h1 ⊢; omega
  let map1 (v : S.H.G.Vertex) : M₁.Vertex :=
    if h : v ≠ v₀ then eV₁.symm (Sum.inl ⟨v, hd₁.symm ▸ h⟩) else u_t₁
  have hmap1_ne {v : S.H.G.Vertex} (hv : v ≠ v₀) :
      map1 v = eV₁.symm (Sum.inl ⟨v, hd₁.symm ▸ hv⟩) := by simp [map1, hv]
  let verts1 : List M₁.Vertex := replacePairList v₀ u_big u_t₁ map1 S.JB.verts
  have hnodup1 : verts1.Nodup := replacePairList_nodup S.JB.nodup hut1_ne_ubig.symm
    (fun x _ hxv ↦ by
      rw [hmap1_ne hxv]
      exact ⟨fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective h),
        fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective h)⟩)
    (fun x _ y _ hxv hyv heq ↦ by
      rw [hmap1_ne hxv, hmap1_ne hyv] at heq
      exact congrArg Subtype.val (Sum.inl.inj (eV₁.symm.injective heq)))
  have hchain1 : verts1.IsChain (NextBoundaryRG M₁ outerFace₁) :=
    replacePairList_isChain S.JB.nodup S.JB.isChain
      (splitRG_bdry_nextBoundary_false_true M w₀ hunit_pos hs₁_lt)
      (fun u hne hnb ↦ by
        rw [hmap1_ne hne]; rw [NextBoundary_iff_nextBoundaryRG, ← hd₁] at hnb
        exact splitRG_bdry_nextBoundary_left M S.H.outerFace S.H.outerFace_simple hw₀ hunit_pos
          hs₁_lt (hd₁.symm ▸ hne) hnb)
      (fun z hne hnb ↦ by
        rw [hmap1_ne hne]; rw [NextBoundary_iff_nextBoundaryRG, ← hd₁] at hnb
        exact splitRG_bdry_nextBoundary_right M S.H.outerFace S.H.outerFace_simple hw₀ hunit_pos
          hs₁_lt (hd₁.symm ▸ hne) hnb)
      (fun u z hu hz hnb ↦ by
        rw [hmap1_ne hu, hmap1_ne hz]; rw [NextBoundary_iff_nextBoundaryRG] at hnb
        exact splitRG_bdry_nextBoundary_other M S.H.outerFace hw₀ hunit_pos hs₁_lt
          (hd₁.symm ▸ hu) (hd₁.symm ▸ hz) hnb)
  let mkInl2 (v₁ : M₁.Vertex) (hv₁ : v₁ ≠ u_big) : H'.G.Vertex :=
    eV₂.symm (Sum.inl ⟨v₁, hd₂_vert.symm ▸ hv₁⟩)
  let map2 (v₁ : M₁.Vertex) : H'.G.Vertex :=
    if h : v₁ ≠ u_big then mkInl2 v₁ h else u_mid
  have hmap2_ne {v₁ : M₁.Vertex} (hv₁ : v₁ ≠ u_big) :
      map2 v₁ = eV₂.symm (Sum.inl ⟨v₁, hd₂_vert.symm ▸ hv₁⟩) := by
    dsimp only [map2]
    split_ifs
    rfl
  let verts2 : List H'.G.Vertex := replacePairList u_big u_rem u_mid map2 verts1
  have hmem_verts1 (v₁ : M₁.Vertex) :
      v₁ ∈ verts1 ↔ (v₀ ∈ S.JB.verts ∧ (v₁ = u_big ∨ v₁ = u_t₁)) ∨
        ∃ x ∈ S.JB.verts, x ≠ v₀ ∧ map1 x = v₁ :=
    mem_replacePairList_iff v₀ u_big u_t₁ map1 S.JB.verts v₁
  have hmem_verts2 (v' : H'.G.Vertex) :
      v' ∈ verts2 ↔ (v₀ ∈ S.JB.verts ∧ (v' = u_rem ∨ v' = u_mid ∨ v' = u_t)) ∨
        ∃ (v : S.H.G.Vertex) (hv : v ≠ v₀), v ∈ S.JB.verts ∧ mapO v hv = v' := by
    dsimp only [verts2]
    rw [mem_replacePairList_iff]
    constructor
    · rintro (⟨h1, rfl | rfl⟩ | ⟨v₁, hv₁, hvn, rfl⟩)
      · have hv0 : v₀ ∈ S.JB.verts := by
          rcases (hmem_verts1 u_big).mp h1 with ⟨hv0, _⟩ | ⟨x, _, hxn, hx⟩
          · exact hv0
          · rw [hmap1_ne hxn] at hx
            exact absurd hx (fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective h))
        exact Or.inl ⟨hv0, Or.inl rfl⟩
      · have hv0 : v₀ ∈ S.JB.verts := by
          rcases (hmem_verts1 u_big).mp h1 with ⟨hv0, _⟩ | ⟨x, _, hxn, hx⟩
          · exact hv0
          · rw [hmap1_ne hxn] at hx
            exact absurd hx (fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective h))
        exact Or.inl ⟨hv0, Or.inr (Or.inl rfl)⟩
      · rcases (hmem_verts1 v₁).mp hv₁ with ⟨hv0, rfl | rfl⟩ | ⟨v, hvJ, hvn0, rfl⟩
        · exact absurd rfl hvn
        · rw [hmap2_ne hvn]; exact Or.inl ⟨hv0, Or.inr (Or.inr rfl)⟩
        · rw [hmap2_ne hvn]
          refine Or.inr ⟨v, hvn0, hvJ, ?_⟩
          dsimp only [mapO]; congr 1; exact congrArg Sum.inl (Subtype.ext (hmap1_ne hvn0).symm)
    · rintro (⟨hv0, rfl | rfl | rfl⟩ | ⟨v, hv, hvJ, rfl⟩)
      · exact Or.inl ⟨(hmem_verts1 u_big).mpr (Or.inl ⟨hv0, Or.inl rfl⟩), Or.inl rfl⟩
      · exact Or.inl ⟨(hmem_verts1 u_big).mpr (Or.inl ⟨hv0, Or.inl rfl⟩), Or.inr rfl⟩
      · refine Or.inr ⟨u_t₁, (hmem_verts1 u_t₁).mpr (Or.inl ⟨hv0, Or.inr rfl⟩), hut1_ne_ubig, ?_⟩
        rw [hmap2_ne hut1_ne_ubig]
      · have hne1 : map1 v ≠ u_big := by
          rw [hmap1_ne hv]; exact fun h ↦ Sum.inl_ne_inr (eV₁.symm.injective h)
        refine Or.inr ⟨map1 v, (hmem_verts1 (map1 v)).mpr (Or.inr ⟨v, hvJ, hv, rfl⟩), hne1, ?_⟩
        rw [hmap2_ne hne1]
        dsimp only [mapO]; congr 1; exact congrArg Sum.inl (Subtype.ext (hmap1_ne hv))
  let JB' : BoundaryInterval H' :=
    { verts := verts2
      all_bdry := fun v' hv' ↦ by
        rcases (hmem_verts2 v').mp hv' with ⟨_, rfl | rfl | rfl⟩ | ⟨v, hv, hvJ, rfl⟩
        · exact hurem_bdry
        · exact humid_bdry
        · exact hut_bdry
        · exact (mapO_bdry hv).mpr (S.JB.all_bdry v hvJ)
      nodup := replacePairList_nodup hnodup1 hmid_r.symm
        (fun x _ hxb ↦ by
          rw [hmap2_ne hxb]
          exact ⟨fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h),
            fun h ↦ Sum.inl_ne_inr (eV₂.symm.injective h)⟩)
        (fun x _ y _ hxb hyb heq ↦ by
          rw [hmap2_ne hxb, hmap2_ne hyb] at heq
          exact congrArg Subtype.val (Sum.inl.inj (eV₂.symm.injective heq)))
      isChain := replacePairList_isChain hnodup1 hchain1
        ((NextBoundary_iff_nextBoundaryRG H' u_rem u_mid).mpr
          (splitRG_bdry_nextBoundary_false_true M₁ w₀₁ (by decide) hs₂_lt))
        (fun w hne hnb ↦ by
          rw [hmap2_ne hne]
          refine (NextBoundary_iff_nextBoundaryRG H'
            (eV₂.symm (Sum.inl ⟨w, hd₂_vert.symm ▸ hne⟩)) u_rem).mpr ?_
          rw [← hd₂_vert] at hnb
          exact splitRG_bdry_nextBoundary_left M₁ outerFace₁ hsimple₁ hw₀₁ (by decide) hs₂_lt
            (hd₂_vert.symm ▸ hne) hnb)
        (fun z hne hnb ↦ by
          rw [hmap2_ne hne]
          refine (NextBoundary_iff_nextBoundaryRG H' u_mid
            (eV₂.symm (Sum.inl ⟨z, hd₂_vert.symm ▸ hne⟩))).mpr ?_
          rw [← hd₂_vert] at hnb
          exact splitRG_bdry_nextBoundary_right M₁ outerFace₁ hsimple₁ hw₀₁ (by decide) hs₂_lt
            (hd₂_vert.symm ▸ hne) hnb)
        (fun u z hu hz hnb ↦ by
          rw [hmap2_ne hu, hmap2_ne hz]
          refine (NextBoundary_iff_nextBoundaryRG H'
            (eV₂.symm (Sum.inl ⟨u, hd₂_vert.symm ▸ hu⟩))
            (eV₂.symm (Sum.inl ⟨z, hd₂_vert.symm ▸ hz⟩))).mpr ?_
          exact splitRG_bdry_nextBoundary_other M₁ outerFace₁ hw₀₁ (by decide) hs₂_lt
            (hd₂_vert.symm ▸ hu) (hd₂_vert.symm ▸ hz) hnb) }
  let newVerts : Finset H'.G.Vertex := {u_t, u_mid, u_rem}
  have hmem_new (v' : H'.G.Vertex) :
      v' ∈ newVerts ↔ v' = u_t ∨ v' = u_mid ∨ v' = u_rem := by
    dsimp only [newVerts]; rw [mem_insert, mem_insert, mem_singleton]
  have hnot_mem : ∀ {v : S.H.G.Vertex} (hv : v ≠ v₀), mapO v hv ∉ newVerts := fun hv hc ↦ by
    rcases (hmem_new _).mp hc with h | h | h
    · exact (hmap_ne' hv).1 h
    · exact (hmap_ne' hv).2.1 h
    · exact (hmap_ne' hv).2.2 h
  have hsurj' : ∀ v' ∉ newVerts, ∃ (v : S.H.G.Vertex) (hv : v ≠ v₀), mapO v hv = v' :=
      fun v' hv' ↦ by
    have hne : v' ≠ u_t ∧ v' ≠ u_mid ∧ v' ≠ u_rem := by
      rw [hmem_new, not_or, not_or] at hv'; exact hv'
    obtain ⟨v, hv, he⟩ := hmap_surj v' hne.1 hne.2.1 hne.2.2
    exact ⟨v, hd₁ ▸ hv, he⟩
  let S' : ValidState m := mkSplitValidState S v₀ H' JB' newVerts mapO hmap_inj' hsurj' hmap_deg'
    mapO_lbl mapO_bdry
    (fun {v} hv hmJ ↦ by
      rcases (hmem_verts2 (mapO v hv)).mp hmJ with ⟨_, h | h | h⟩ | ⟨w, hw, hwJ, heq⟩
      · exact absurd h (hmap_ne' hv).2.2
      · exact absurd h (hmap_ne' hv).2.1
      · exact absurd h (hmap_ne' hv).1
      · exact (hmap_inj' hw hv heq) ▸ hwJ)
    (fun v' hv' _ hvS' ↦ by
      rw [HalfDessin.IsSpecial_def] at hvS'
      rcases (hmem_new v').mp hv' with rfl | rfl | rfl
      · rw [hut_deg]; rw [hut_lbl] at hvS'
        have hLne : L ≠ .r := by rcases hvS' with h | h <;> cases Option.some.inj h <;> decide
        simp [unit, hLne]
      · rw [humid_lbl] at hvS'; simp at hvS'
      · rw [hurem_deg]; rw [hurem_lbl] at hvS'
        have hLne : L ≠ .r := by rcases hvS' with h | h <;> cases Option.some.inj h <;> decide
        have hu_eq : unit = m := by simp [unit, hLne]
        rw [hu_eq]
        have hsub : S.H.G.vertexDegree v₀ - m - 1 = m * (k - 1) := by
          rw [hu_eq] at hk; rw [Nat.mul_sub_left_distrib, mul_one]; omega
        rw [hsub]; exact ⟨k - 1, rfl⟩)
    (fun v' hv' hnb' _ ↦ by
      rcases (hmem_new v').mp hv' with rfl | rfl | rfl <;>
        [exact absurd hut_bdry hnb'; exact absurd humid_bdry hnb'; exact absurd hurem_bdry hnb'])
  have hr_eq : S.JB.rCount ≤ JB'.rCount ∧ S.JB.rDegSum ≤ JB'.rDegSum := by
    let mapJ (v : S.H.G.Vertex) : H'.G.Vertex := if h : v ≠ v₀ then mapO v h else u_t
    have hmapJ_ne {v : S.H.G.Vertex} (hv : v ≠ v₀) : mapJ v = mapO v hv := by simp [mapJ, hv]
    have hrest_bij : (S.JB.rSet.erase v₀).card = ((JB'.rSet.erase u_t).erase u_rem).card ∧
        (∑ v ∈ S.JB.rSet.erase v₀, 2 * (S.H.G.vertexDegree v - 1)) =
          ∑ v' ∈ (JB'.rSet.erase u_t).erase u_rem, 2 * (H'.G.vertexDegree v' - 1) := by
      have hm : ∀ v ∈ S.JB.rSet.erase v₀, mapJ v ∈ (JB'.rSet.erase u_t).erase u_rem :=
        fun v hv ↦ by
          rcases mem_erase.mp hv with ⟨hvn, hvR⟩
          rcases (BoundaryInterval.mem_rSet_iff S.JB v).mp hvR with ⟨hvJ, hvL⟩
          rw [hmapJ_ne hvn]
          refine mem_erase.mpr ⟨(hmap_ne' hvn).2.2, mem_erase.mpr ⟨(hmap_ne' hvn).1, ?_⟩⟩
          exact (BoundaryInterval.mem_rSet_iff JB' _).mpr
            ⟨(hmem_verts2 _).mpr (Or.inr ⟨v, hvn, hvJ, rfl⟩), (mapO_lbl hvn).trans hvL⟩
      have hi : ∀ v₁ ∈ S.JB.rSet.erase v₀, ∀ v₂ ∈ S.JB.rSet.erase v₀,
          mapJ v₁ = mapJ v₂ → v₁ = v₂ := fun v₁ h1 v₂ h2 heq ↦ by
        have hn1 : v₁ ≠ v₀ := (mem_erase.mp h1).1
        have hn2 : v₂ ≠ v₀ := (mem_erase.mp h2).1
        rw [hmapJ_ne hn1, hmapJ_ne hn2] at heq
        exact hmap_inj' hn1 hn2 heq
      have hs : ∀ v' ∈ (JB'.rSet.erase u_t).erase u_rem,
          ∃ v, ∃ (_ : v ∈ S.JB.rSet.erase v₀), mapJ v = v' := fun v' hv' ↦ by
        rcases mem_erase.mp hv' with ⟨hr, hv''⟩
        rcases mem_erase.mp hv'' with ⟨ht, hv'R⟩
        rcases (BoundaryInterval.mem_rSet_iff JB' v').mp hv'R with ⟨hv'J, hv'L⟩
        rcases (hmem_verts2 v').mp hv'J with ⟨_, rfl | rfl | rfl⟩ | ⟨v, hv, hvJ, rfl⟩
        · exact absurd rfl hr
        · rw [humid_lbl] at hv'L; simp at hv'L
        · exact absurd rfl ht
        · rw [mapO_lbl hv] at hv'L
          exact ⟨v, mem_erase.mpr ⟨hv, (BoundaryInterval.mem_rSet_iff S.JB v).mpr ⟨hvJ, hv'L⟩⟩,
            hmapJ_ne hv⟩
      refine ⟨card_bij (fun v _ ↦ mapJ v) hm hi hs,
        sum_bij (fun v _ ↦ mapJ v) hm hi hs fun v hv ↦ by
          have hn : v ≠ v₀ := (mem_erase.mp hv).1
          rw [hmapJ_ne hn, hmap_deg' hn]⟩
    rw [BoundaryInterval.rCount_def, BoundaryInterval.rCount_def,
      BoundaryInterval.rDegSum_def, BoundaryInterval.rDegSum_def]
    by_cases hv0_r : v₀ ∈ S.JB.rSet
    · have hv0J : v₀ ∈ S.JB.verts := ((BoundaryInterval.mem_rSet_iff S.JB v₀).mp hv0_r).1
      have hLr : L = .r := by
        have h := ((BoundaryInterval.mem_rSet_iff S.JB v₀).mp hv0_r).2
        rw [hL] at h; exact Option.some.inj h
      have hunit : unit = 1 := by simp [unit, hLr]
      have hut_mem_r : u_t ∈ JB'.rSet := (BoundaryInterval.mem_rSet_iff JB' u_t).mpr
        ⟨(hmem_verts2 u_t).mpr (Or.inl ⟨hv0J, Or.inr (Or.inr rfl)⟩), by rw [hut_lbl, hLr]⟩
      have hurem_mem_r : u_rem ∈ JB'.rSet.erase u_t := mem_erase.mpr ⟨hut_r.symm,
        (BoundaryInterval.mem_rSet_iff JB' u_rem).mpr
          ⟨(hmem_verts2 u_rem).mpr (Or.inl ⟨hv0J, Or.inl rfl⟩), by rw [hurem_lbl, hLr]⟩⟩
      have hcard_l : S.JB.rSet.card = (S.JB.rSet.erase v₀).card + 1 :=
        (card_erase_add_one hv0_r).symm
      have hcard_r : JB'.rSet.card = ((JB'.rSet.erase u_t).erase u_rem).card + 2 := by
        have h1 : JB'.rSet.card = (JB'.rSet.erase u_t).card + 1 :=
          (card_erase_add_one hut_mem_r).symm
        have h2 : (JB'.rSet.erase u_t).card = ((JB'.rSet.erase u_t).erase u_rem).card + 1 :=
          (card_erase_add_one hurem_mem_r).symm
        omega
      have hsum_l : (∑ v ∈ S.JB.rSet, 2 * (S.H.G.vertexDegree v - 1)) =
          2 * (S.H.G.vertexDegree v₀ - 1) +
            ∑ v ∈ S.JB.rSet.erase v₀, 2 * (S.H.G.vertexDegree v - 1) :=
        (add_sum_erase _ _ hv0_r).symm
      have hsum_r : (∑ v' ∈ JB'.rSet, 2 * (H'.G.vertexDegree v' - 1)) =
          2 * (H'.G.vertexDegree u_t - 1) + 2 * (H'.G.vertexDegree u_rem - 1) +
            ∑ v' ∈ (JB'.rSet.erase u_t).erase u_rem, 2 * (H'.G.vertexDegree v' - 1) := by
        rw [← add_sum_erase JB'.rSet _ hut_mem_r,
          ← add_sum_erase (JB'.rSet.erase u_t) _ hurem_mem_r]
        ring
      refine ⟨by omega, ?_⟩
      rw [hsum_l, hsum_r, hrest_bij.2, hut_deg, hurem_deg, hunit]
      have h3 : 3 ≤ S.H.G.vertexDegree v₀ := by rw [← hunit] at hdeg; omega
      omega
    · have hut_nr : u_t ∉ JB'.rSet := fun hc ↦ hv0_r <| by
        rcases (BoundaryInterval.mem_rSet_iff JB' u_t).mp hc with ⟨hJ, hR⟩
        rcases (hmem_verts2 u_t).mp hJ with ⟨hv0J, _⟩ | ⟨v, hv, _, heq⟩
        · have hLr : L = .r := by rw [hut_lbl] at hR; exact Option.some.inj hR
          exact (BoundaryInterval.mem_rSet_iff S.JB v₀).mpr ⟨hv0J, by rw [hL, hLr]⟩
        · exact absurd heq (hmap_ne' hv).1
      have hurem_nr : u_rem ∉ JB'.rSet.erase u_t := fun hc ↦ hv0_r <| by
        rcases (BoundaryInterval.mem_rSet_iff JB' u_rem).mp (mem_erase.mp hc).2 with ⟨hJ, hR⟩
        rcases (hmem_verts2 u_rem).mp hJ with ⟨hv0J, _⟩ | ⟨v, hv, _, heq⟩
        · have hLr : L = .r := by rw [hurem_lbl] at hR; exact Option.some.inj hR
          exact (BoundaryInterval.mem_rSet_iff S.JB v₀).mpr ⟨hv0J, by rw [hL, hLr]⟩
        · exact absurd heq (hmap_ne' hv).2.2
      rw [erase_eq_of_notMem hv0_r, erase_eq_of_notMem hurem_nr, erase_eq_of_notMem hut_nr]
        at hrest_bij
      exact ⟨le_of_eq hrest_bij.1, le_of_eq hrest_bij.2⟩
  have hut_not_exc : u_t ∉ splitExcB S v₀ H' mapO :=
    not_mem_splitExcB_of_not S H' newVerts mapO hnot_mem ((hmem_new u_t).mpr (Or.inl rfl))
  have hurem_not_exc : u_rem ∉ splitExcB S v₀ H' mapO :=
    not_mem_splitExcB_of_not S H' newVerts mapO hnot_mem
      ((hmem_new u_rem).mpr (Or.inr (Or.inr rfl)))
  have hw (L' : DessinLabel) (hL' : L' = .p ∨ L' = .q) :
      halfWeightedCount S'.H S'.excB m L' = halfWeightedCount S.H S.excB m L' := by
    change halfWeightedCount H' (splitExcB S v₀ H' mapO) m L' = halfWeightedCount S.H S.excB m L'
    refine mkSplitValidState_halfWeightedCount_eq S v₀ H' newVerts mapO hmap_inj' hnot_mem hsurj'
      hmap_deg' mapO_lbl mapO_bdry L' ?_
    have hsum3 : (∑ v' ∈ newVerts, halfVertexWeight H' (splitExcB S v₀ H' mapO) m L' v') =
        halfVertexWeight H' (splitExcB S v₀ H' mapO) m L' u_t +
        halfVertexWeight H' (splitExcB S v₀ H' mapO) m L' u_mid +
        halfVertexWeight H' (splitExcB S v₀ H' mapO) m L' u_rem :=
      sum_triple_eq u_t u_mid u_rem _ hut_m hut_r hmid_r
    have hmid0 : halfVertexWeight H' (splitExcB S v₀ H' mapO) m L' u_mid = 0 :=
      halfVertexWeight_of_ne H' _ m L' (by rw [humid_lbl]; simp)
    rw [hsum3, hmid0]
    by_cases hLL' : L = L'
    · subst hLL'
      rw [halfVertexWeight_bdry_notMem S.H S.excB m L hL hv₀ hvnE,
        halfVertexWeight_bdry_notMem H' _ m L hut_lbl hut_bdry hut_not_exc,
        halfVertexWeight_bdry_notMem H' _ m L hurem_lbl hurem_bdry hurem_not_exc,
        hut_deg, hurem_deg]
      have hLne : L ≠ .r := by rcases hL' with rfl | rfl <;> decide
      have hunit : unit = m := by simp [unit, hLne]
      have hk' : S.H.G.vertexDegree v₀ - 1 = m * k := by
        have hk0 := hk; dsimp only [unit] at hk0
        rwa [ite_eq_right_iff.mpr (fun hc ↦ (hLne hc).elim)] at hk0
      have hsub : S.H.G.vertexDegree v₀ - m - 1 = (k - 1) * m := by
        rw [Nat.sub_right_comm, hk', Nat.sub_mul, one_mul, mul_comm]
      rw [hk', hunit, show m * k = k * m by ring, Nat.mul_div_cancel _ S.hm,
        show m + 1 - 1 = m from by omega, Nat.div_self S.hm, hsub, Nat.mul_div_cancel _ S.hm]
      omega
    · rw [halfVertexWeight_of_ne S.H S.excB m L'
          (by rw [hL]; exact fun h ↦ hLL' (Option.some.inj h)),
        halfVertexWeight_of_ne H' _ m L'
          (by rw [hut_lbl]; exact fun h ↦ hLL' (Option.some.inj h)),
        halfVertexWeight_of_ne H' _ m L'
          (by rw [hurem_lbl]; exact fun h ↦ hLL' (Option.some.inj h))]
  have hint_both' := mkSplitValidState_bdry_int_inv S S' v₀ H' rfl newVerts mapO hmap_inj' hsurj'
    hmap_deg' mapO_lbl mapO_bdry hv₀ fun v' hv' ↦ by
      rcases (hmem_new v').mp hv' with rfl | rfl | rfl <;>
        [exact hut_bdry; exact humid_bdry; exact hurem_bdry]
  have hex_lt : bdryExcess S' < bdryExcess S := by
    change (∑ v' : H'.G.Vertex, bdryVertexExcess H' (splitExcB S v₀ H' mapO) m v') <
      ∑ v : S.H.G.Vertex, bdryVertexExcess S.H S.excB m v
    have hexc_iff {v : S.H.G.Vertex} (hv : v ≠ v₀) :
        mapO v hv ∈ splitExcB S v₀ H' mapO ↔ v ∈ S.excB :=
      mem_splitExcB_mapO S H' mapO hmap_inj' hv
    have hsum := sum_newVerts_bij_eq v₀ newVerts mapO hmap_inj' hnot_mem hsurj'
      (bdryVertexExcess S.H S.excB m) (bdryVertexExcess H' (splitExcB S v₀ H' mapO) m)
      fun {v} hv ↦ bdryVertexExcess_map_eq S.H H' S.excB (splitExcB S v₀ H' mapO) m
        (mapO_bdry hv) (mapO_lbl hv) (hmap_deg' hv) (hexc_iff hv)
    have hsum3 : (∑ v' ∈ newVerts, bdryVertexExcess H' (splitExcB S v₀ H' mapO) m v') =
        bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_t +
        bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_mid +
        bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_rem :=
      sum_triple_eq u_t u_mid u_rem _ hut_m hut_r hmid_r
    have hmid0 : bdryVertexExcess H' (splitExcB S v₀ H' mapO) m u_mid = 0 := by
      rw [bdryVertexExcess_bdry_none H' _ m humid_bdry humid_lbl, humid_deg]
    have hle : bdryVertexExcess S.H S.excB m v₀ ≤
        ∑ v : S.H.G.Vertex, bdryVertexExcess S.H S.excB m v :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ v₀)
    have hdeg2 : 2 * unit + 1 ≤ S.H.G.vertexDegree v₀ := by
      have := two_le_vertexDegree_of_bdry S.H hv₀; omega
    have hlt2 := bdryVertexExcess_split_lt S.H H' S.excB (splitExcB S v₀ H' mapO) m S.hm L unit
      rfl hv₀ hL hvnE hut_bdry hut_lbl hut_not_exc hurem_bdry hurem_lbl hurem_not_exc
      hut_deg hurem_deg hdeg2
    rw [hsum, hsum3, hmid0]; omega
  exact ⟨S', (ValidState.StepRel_def S S').mpr ⟨hr_eq.1, hr_eq.2, hw .p (Or.inl rfl),
    hw .q (Or.inr rfl)⟩, hint_both'.1, hint_both'.2, hex_lt⟩

/-- Apply Type (I) boundary vertex splittings until every boundary vertex satisfies target degree
bounds (`IsBdryNormalized`), preserving `IsIntNormalized` and `intCount`. -/
theorem normalizeBdry {m : ℕ} (S : ValidState m) (hint : IsIntNormalized S) :
    ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' ∧ IsBdryNormalized S' ∧
      intCount S' = intCount S := by
  classical
  have haux : ∀ n : ℕ, ∀ S : ValidState m, IsIntNormalized S → bdryExcess S = n →
      ∃ S' : ValidState m, S.StepRel S' ∧ IsIntNormalized S' ∧ IsBdryNormalized S' ∧
        intCount S' = intCount S := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro S hint hn
      by_cases hnorm : IsBdryNormalized S
      · exact ⟨S, ValidState.StepRel.refl S, hint, hnorm, rfl⟩
      · simp only [IsBdryNormalized_def, not_forall, not_and_or, not_le] at hnorm
        obtain ⟨v, hbv, hv⟩ := hnorm
        have hstep : ∃ S₁ : ValidState m, S.StepRel S₁ ∧ IsIntNormalized S₁ ∧
            intCount S₁ = intCount S ∧ bdryExcess S₁ < bdryExcess S := by
          rcases hv with ⟨hL, hdeg⟩ | ⟨hL, hdeg⟩ | ⟨hS, hvnE, hdeg⟩
          · obtain ⟨S₁, hrel₁, hint₁, hcnt₁, hlt₁⟩ :=
              unlabeledBdrySplitStep S v hbv hL hdeg
            exact ⟨S₁, hrel₁, hint₁ hint, hcnt₁, hlt₁⟩
          · obtain ⟨S₁, hrel₁, hint₁, hcnt₁, hlt₁⟩ :=
              labeledBdrySplitStep S v hbv .r hL (one_dvd _) hdeg fun hvE ↦ by
                have hs := (S.hexc v hvE).1
                rw [HalfDessin.IsSpecial_def, hL] at hs; simp at hs
            exact ⟨S₁, hrel₁, hint₁ hint, hcnt₁, hlt₁⟩
          · rw [HalfDessin.IsSpecial_def] at hS
            rcases hS with hp | hq
            · obtain ⟨S₁, hrel₁, hint₁, hcnt₁, hlt₁⟩ :=
                labeledBdrySplitStep S v hbv .p hp (S.hdvd_bdry v hbv
                  (by rw [HalfDessin.IsSpecial_def]; exact Or.inl hp) hvnE) hdeg hvnE
              exact ⟨S₁, hrel₁, hint₁ hint, hcnt₁, hlt₁⟩
            · obtain ⟨S₁, hrel₁, hint₁, hcnt₁, hlt₁⟩ :=
                labeledBdrySplitStep S v hbv .q hq (S.hdvd_bdry v hbv
                  (by rw [HalfDessin.IsSpecial_def]; exact Or.inr hq) hvnE) hdeg hvnE
              exact ⟨S₁, hrel₁, hint₁ hint, hcnt₁, hlt₁⟩
        obtain ⟨S₁, hrel₁, hint₁, hcnt₁, hlt⟩ := hstep
        obtain ⟨S', hrel₂, hint', hnorm', hcnt₂⟩ :=
          ih (bdryExcess S₁) (hn ▸ hlt) S₁ hint₁ rfl
        exact ⟨S', hrel₁.trans hrel₂, hint', hnorm', hcnt₂.trans hcnt₁⟩
  exact haux (bdryExcess S) S hint rfl

end Papers.arxiv_2409_01651
