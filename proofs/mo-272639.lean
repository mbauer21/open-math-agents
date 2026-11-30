import OMAStatements.S_mo_272639

-- Problem: Does it make sense to regard the graph of any function as being a sort-of-null set?
-- Upstream: formal-conjectures statements/mo-272639.lean:0 (declaration OMA.S_mo_272639.main)
-- Credit: @mbauer21 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set

namespace OMA.Proof_mo_272639

abbrev J := Set.Icc (0 : ℝ) 1

noncomputable abbrev mJ : Measure J :=
  Measure.comap (fun x : J => (x : ℝ)) (volume : Measure ℝ)

noncomputable abbrev μJ : Measure (J × J) := mJ.prod mJ

lemma measurableEmbedding_val : MeasurableEmbedding (Subtype.val : J → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

lemma mJ_apply {s : Set J} (hs : MeasurableSet s) :
    mJ s = volume ((Subtype.val : J → ℝ) '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht => measurableEmbedding_val.measurableSet_image.mpr ht) volume hs

lemma map_val_mJ : Measure.map (Subtype.val : J → ℝ) mJ = volume.restrict (Icc (0 : ℝ) 1) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_subtype_coe hs,
    mJ_apply (measurable_subtype_coe hs), Measure.restrict_apply hs]
  congr 1
  ext x
  simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists, exists_and_right,
    exists_eq_right, exists_prop]
  exact and_comm

lemma isFiniteMeasure_mJ : IsFiniteMeasure mJ := by
  constructor
  rw [mJ_apply MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

lemma sigmaFinite_mJ : SigmaFinite mJ := by
  have := isFiniteMeasure_mJ
  infer_instance

/-- Rotation mod 1 on `J = [0, 1]`, fixing the endpoint `1`. -/
noncomputable def rot (c : ℝ) (x : J) : J :=
  if x.val = 1 then x
  else ⟨Int.fract (x.val + c), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma rot_val_of_lt {c : ℝ} {x : J} (hx : x.val < 1) :
    (rot c x).val = Int.fract (x.val + c) := by
  simp [rot, ne_of_lt hx]

lemma rot_lt_one_of_lt {c : ℝ} {x : J} (hx : x.val < 1) : (rot c x).val < 1 := by
  rw [rot_val_of_lt hx]
  exact Int.fract_lt_one _

lemma rot_neg_rot (c : ℝ) (x : J) : rot (-c) (rot c x) = x := by
  by_cases hx : x.val = 1
  · simp [rot, hx]
  · have hlt : x.val < 1 := lt_of_le_of_ne x.2.2 hx
    have hlt' : (rot c x).val < 1 := rot_lt_one_of_lt hlt
    apply Subtype.ext
    rw [rot_val_of_lt hlt', rot_val_of_lt hlt]
    have h1 : Int.fract (x.val + c) + -c = x.val - (⌊x.val + c⌋ : ℝ) := by
      rw [Int.fract]; ring
    rw [h1, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨x.2.1, hlt⟩]

lemma rot_rot_neg (c : ℝ) (x : J) : rot c (rot (-c) x) = x := by
  simpa using rot_neg_rot (-c) x

lemma measurable_rot (c : ℝ) : Measurable (rot c) := by
  refine measurableEmbedding_val.measurable_comp_iff.mp ?_
  have hset : MeasurableSet {x : J | x.val = 1} :=
    measurableSet_eq_fun measurable_subtype_coe measurable_const
  have h1 : Measurable (fun x : J => x.val) := measurable_subtype_coe
  have h2 : Measurable (fun x : J => Int.fract (x.val + c)) :=
    measurable_fract.comp (measurable_subtype_coe.add_const c)
  have heq : (Subtype.val ∘ rot c) =
      fun x : J => if x.val = 1 then x.val else Int.fract (x.val + c) := by
    ext x; simp only [Function.comp_apply]; unfold rot; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hset h1 h2

lemma rot_eq_piecewise {c : ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Int.fract (x + c) =
      if x < 1 - Int.fract c then x + Int.fract c else x + Int.fract c - 1 := by
  have hc0 : 0 ≤ Int.fract c := Int.fract_nonneg c
  have hc1 : Int.fract c < 1 := Int.fract_lt_one c
  have hshift : Int.fract (x + c) = Int.fract (x + Int.fract c) := by
    have : x + c = (x + Int.fract c) + (⌊c⌋ : ℝ) := by rw [Int.fract]; ring
    rw [this, Int.fract_add_intCast]
  rw [hshift]
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have hle : 1 - Int.fract c ≤ x := not_lt.mp h
    have hfr : Int.fract (x + Int.fract c) = Int.fract (x + Int.fract c - 1) := by
      rw [← Int.fract_add_one (x + Int.fract c - 1)]
      congr 1; ring
    rw [hfr]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma volume_restrict_Ico_add (a b d : ℝ) :
    Measure.map (fun x : ℝ => x + d) (volume.restrict (Ico a b)) =
      volume.restrict (Ico (a + d) (b + d)) := by
  refine Measure.ext fun s hs => ?_
  have hmeas : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ => x + d) ⁻¹' (s ∩ Ico (a + d) (b + d)) =
      ((fun x : ℝ => x + d) ⁻¹' s) ∩ Ico a b := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  rw [← hpre, ← Measure.map_apply hmeas (hs.inter measurableSet_Ico),
    MeasureTheory.map_add_right_eq_self]

lemma measurePreserving_rot (c : ℝ) : MeasurePreserving (rot c) mJ mJ := by
  refine ⟨measurable_rot c, ?_⟩
  apply measurableEmbedding_val.map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_rot c), map_val_mJ]
  set c' : ℝ := Int.fract c
  have hc0 : 0 ≤ c' := Int.fract_nonneg c
  have hc1 : c' < 1 := Int.fract_lt_one c
  set g : ℝ → ℝ := fun x => if x = 1 then 1 else Int.fract (x + c)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
      (measurable_fract.comp (measurable_id.add_const c))
  have hcomp : (Subtype.val ∘ rot c) = g ∘ Subtype.val := by
    ext x; simp only [Function.comp_apply, g, rot]; split_ifs with h
    · exact h
    · rfl
  rw [hcomp, ← Measure.map_map hg_meas measurable_subtype_coe, map_val_mJ]
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  have hunion : Ico (0 : ℝ) 1 = Ico 0 (1 - c') ∪ Ico (1 - c') 1 :=
    (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (1 - c')) (Ico (1 - c') 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hdisj2 : Disjoint (Ico (0 : ℝ) c') (Ico c' 1) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have h1 : Measure.map g (volume.restrict (Ico (0 : ℝ) (1 - c'))) =
      volume.restrict (Ico c' 1) := by
    have heq : EqOn g (fun x => x + c') (Ico (0 : ℝ) (1 - c')) := by
      intro x hx
      have hx1 : x < 1 := by linarith [hx.2]
      simp only [g, ne_of_lt hx1, ↓reduceIte]
      rw [rot_eq_piecewise hx.1 hx1, if_pos hx.2]
    have hae : g =ᵐ[volume.restrict (Ico (0 : ℝ) (1 - c'))] (fun x => x + c') :=
      (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall heq)
    rw [Measure.map_congr hae, volume_restrict_Ico_add]
    congr 1; ext y; simp only [mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  have h2 : Measure.map g (volume.restrict (Ico (1 - c') 1)) =
      volume.restrict (Ico (0 : ℝ) c') := by
    have heq : EqOn g (fun x => x + (c' - 1)) (Ico (1 - c') 1) := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith [hx.1]
      simp only [g, ne_of_lt hx.2, ↓reduceIte]
      rw [rot_eq_piecewise hx0 hx.2, if_neg (not_lt.mpr hx.1)]
      ring
    have hae : g =ᵐ[volume.restrict (Ico (1 - c') 1)] (fun x => x + (c' - 1)) :=
      (ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall heq)
    rw [Measure.map_congr hae, volume_restrict_Ico_add]
    congr 1; ext y; simp only [mem_Ico]; constructor <;> intro h <;> constructor <;> linarith
  calc Measure.map g (volume.restrict (Ico (0 : ℝ) 1))
      = Measure.map g (volume.restrict (Ico 0 (1 - c') ∪ Ico (1 - c') 1)) := by rw [hunion]
    _ = Measure.map g (volume.restrict (Ico 0 (1 - c')) + volume.restrict (Ico (1 - c') 1)) := by
        rw [Measure.restrict_union hdisj measurableSet_Ico]
    _ = Measure.map g (volume.restrict (Ico 0 (1 - c'))) +
        Measure.map g (volume.restrict (Ico (1 - c') 1)) := Measure.map_add _ _ hg_meas
    _ = volume.restrict (Ico 0 c') + volume.restrict (Ico c' 1) := by rw [h1, h2, add_comm]
    _ = volume.restrict (Ico 0 c' ∪ Ico c' 1) :=
        (Measure.restrict_union hdisj2 measurableSet_Ico).symm
    _ = volume.restrict (Ico 0 1) := by rw [Ico_union_Ico_eq_Ico hc0 hc1.le]

/-- Mod-1 horizontal shear on `J × J`. -/
noncomputable def shear (q : ℝ) (p : J × J) : J × J :=
  (rot (q * p.2.val) p.1, p.2)

lemma shear_bijective (q : ℝ) : Function.Bijective (shear q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shear (-q), ?_, ?_⟩
  · intro p
    ext1
    · simpa [shear, neg_mul] using rot_neg_rot (q * p.2.val) p.1
    · rfl
  · intro p
    ext1
    · simpa [shear, neg_mul] using rot_rot_neg (q * p.2.val) p.1
    · rfl

lemma measurable_shear (q : ℝ) : Measurable (shear q) := by
  refine Measurable.prodMk ?_ measurable_snd
  refine measurableEmbedding_val.measurable_comp_iff.mp ?_
  have hset : MeasurableSet {p : J × J | p.1.val = 1} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp measurable_fst) measurable_const
  have h1 : Measurable (fun p : J × J => p.1.val) := measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : J × J => Int.fract (p.1.val + q * p.2.val)) :=
    measurable_fract.comp (h1.add (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)))
  have heq : (Subtype.val ∘ fun p : J × J => rot (q * p.2.val) p.1) =
      fun p : J × J => if p.1.val = 1 then p.1.val else Int.fract (p.1.val + q * p.2.val) := by
    ext p; simp only [Function.comp_apply]; unfold rot; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hset h1 h2

lemma measurePreserving_shear (q : ℝ) : MeasurePreserving (shear q) μJ μJ := by
  have := sigmaFinite_mJ
  refine ⟨measurable_shear q, ?_⟩
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (measurable_shear q) hE]
  rw [Measure.prod_apply_symm (measurable_shear q hE), Measure.prod_apply_symm hE]
  refine lintegral_congr fun y => ?_
  have hsec : (fun x : J => (x, y)) ⁻¹' (shear q ⁻¹' E) =
      rot (q * y.val) ⁻¹' ((fun x : J => (x, y)) ⁻¹' E) := by
    ext x; rfl
  rw [hsec]
  exact (measurePreserving_rot (q * y.val)).measure_preimage
    (hE.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- Rational slope in `(0, 1)` avoiding all ratios `a / d` for pairs `(a, d)` in `L`. -/
lemma exists_good_slope (L : List (ℚ × ℚ)) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧
      ∀ p ∈ L, (p.1 ≠ 0 ∨ p.2 ≠ 0) → p.1 - q * p.2 ≠ 0 := by
  let bad : Finset ℚ := (L.map fun p => p.1 / p.2).toFinset
  let cands : Finset ℚ := (Finset.range (L.length + 1)).image (fun j : ℕ => (1 : ℚ) / (j + 2))
  have hinj : Function.Injective (fun j : ℕ => (1 : ℚ) / (j + 2)) := by
    intro a b hab
    have h1 : (a : ℚ) + 2 = (b : ℚ) + 2 := by
      have := congrArg Inv.inv hab
      simpa [one_div] using this
    exact_mod_cast add_right_cancel h1
  have hcard_cands : cands.card = L.length + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hcard_bad : bad.card ≤ L.length := by
    calc bad.card ≤ (L.map fun p => p.1 / p.2).length := List.toFinset_card_le _
      _ = L.length := List.length_map _
  have hne : (cands \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : cands ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨q, hq⟩ := hne
  rw [Finset.mem_sdiff] at hq
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq.1
  refine ⟨(1 : ℚ) / (j + 2), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · intro p hp hnz hzero
    by_cases hp2 : p.2 = 0
    · simp [hp2] at hzero hnz
      exact hnz hzero
    · have hqeq : (1 : ℚ) / (j + 2) = p.1 / p.2 := by
        rw [eq_div_iff hp2]; linarith
      apply hq.2
      rw [hqeq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)

lemma fract_eq_implies_eq_of_abs_lt_one {a b : ℝ} (hfrac : Int.fract a = Int.fract b)
    (hdiff : |a - b| < 1) : a = b := by
  have hsub : a - b = ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) := by
    have ha : a = Int.fract a + (⌊a⌋ : ℝ) := by rw [Int.fract]; ring
    have hb : b = Int.fract b + (⌊b⌋ : ℝ) := by rw [Int.fract]; ring
    push_cast; linarith
  rw [hsub, ← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt, abs_lt] at hdiff
  have hz : ⌊a⌋ - ⌊b⌋ = 0 := by omega
  rw [hz, Int.cast_zero] at hsub
  linarith

end OMA.Proof_mo_272639

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  classical
  dsimp only
  intro hall
  -- Choose a Q-basis of R and linearly order its index type
  obtain ⟨ι, ⟨B⟩⟩ := Module.Basis.exists_basis ℚ ℝ
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  -- Signature of (u, v) in R x R: list of rational coefficient pairs along sorted combined support
  let supp (u v : ℝ) : Finset ι := (B.repr u).support ∪ (B.repr v).support
  let sig (u v : ℝ) : List (ℚ × ℚ) :=
    ((supp u v).sort (· ≤ ·)).map (fun i => (B.repr u i, B.repr v i))
  -- Countably many signatures
  have hne_sig : Nonempty (List (ℚ × ℚ)) := ⟨[]⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (List (ℚ × ℚ))
  -- For each n, choose a good rational slope q n in (0, 1) for signature (enum n)
  let q : ℕ → ℚ := fun n => (OMA.Proof_mo_272639.exists_good_slope (enum n)).choose
  have hq_spec (n : ℕ) := (OMA.Proof_mo_272639.exists_good_slope (enum n)).choose_spec
  have hq_pos (n : ℕ) : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast (hq_spec n).1
  have hq_lt (n : ℕ) : (q n : ℝ) < 1 := by exact_mod_cast (hq_spec n).2.1
  -- Key injectivity: on the fiber of enum n, (u, v) |-> u - q n * v is injective
  have hfib_inj (n : ℕ) {u₁ v₁ u₂ v₂ : ℝ}
      (hs₁ : sig u₁ v₁ = enum n) (hs₂ : sig u₂ v₂ = enum n)
      (heq : u₁ - (q n : ℝ) * v₁ = u₂ - (q n : ℝ) * v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
    have hsupp_eq (u v : ℝ) (hs : sig u v = enum n) :
        (B.repr (u - (q n : ℝ) * v)).support = supp u v := by
      ext i
      rw [Finsupp.mem_support_iff]
      have hrepr : B.repr (u - (q n : ℝ) * v) i = B.repr u i - q n * B.repr v i := by
        have hsmul : (q n : ℝ) * v = q n • v := (Rat.smul_def (q n) v).symm
        rw [hsmul, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [hrepr]
      constructor
      · intro hne
        by_contra hnot
        have hu : B.repr u i = 0 := by
          by_contra h; exact hnot (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
        have hv : B.repr v i = 0 := by
          by_contra h; exact hnot (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
        simp [hu, hv] at hne
      · intro hi
        have hmem_sort : i ∈ (supp u v).sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
        have hmem_enum : (B.repr u i, B.repr v i) ∈ enum n := by
          rw [← hs]
          exact List.mem_map.mpr ⟨i, hmem_sort, rfl⟩
        have hnz : B.repr u i ≠ 0 ∨ B.repr v i ≠ 0 := by
          rcases Finset.mem_union.mp hi with h | h
          · exact Or.inl (Finsupp.mem_support_iff.mp h)
          · exact Or.inr (Finsupp.mem_support_iff.mp h)
        exact (hq_spec n).2.2 _ hmem_enum hnz
    have hS : supp u₁ v₁ = supp u₂ v₂ := by
      rw [← hsupp_eq u₁ v₁ hs₁, ← hsupp_eq u₂ v₂ hs₂, heq]
    have hmap : ((supp u₁ v₁).sort (· ≤ ·)).map (fun i => (B.repr u₁ i, B.repr v₁ i)) =
        ((supp u₁ v₁).sort (· ≤ ·)).map (fun i => (B.repr u₂ i, B.repr v₂ i)) := by
      simpa [sig, hS] using hs₁.trans hs₂.symm
    have hpt : ∀ i ∈ (supp u₁ v₁).sort (· ≤ ·),
        (B.repr u₁ i, B.repr v₁ i) = (B.repr u₂ i, B.repr v₂ i) :=
      List.map_eq_map_iff.mp hmap
    have hru : B.repr u₁ = B.repr u₂ := by
      ext i
      by_cases hi : i ∈ supp u₁ v₁
      · exact congrArg Prod.fst (hpt i ((Finset.mem_sort _).mpr hi))
      · have hi2 : i ∉ supp u₂ v₂ := hS ▸ hi
        have hu1 : B.repr u₁ i = 0 := by
          by_contra h; exact hi (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
        have hu2 : B.repr u₂ i = 0 := by
          by_contra h; exact hi2 (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
        rw [hu1, hu2]
    have hrv : B.repr v₁ = B.repr v₂ := by
      ext i
      by_cases hi : i ∈ supp u₁ v₁
      · exact congrArg Prod.snd (hpt i ((Finset.mem_sort _).mpr hi))
      · have hi2 : i ∉ supp u₂ v₂ := hS ▸ hi
        have hv1 : B.repr v₁ i = 0 := by
          by_contra h; exact hi (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
        have hv2 : B.repr v₂ i = 0 := by
          by_contra h; exact hi2 (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
        rw [hv1, hv2]
    exact ⟨B.repr.injective hru, B.repr.injective hrv⟩
  -- Target positive-measure square S = [0, 1/2) x [0, 1/2) inside J x J
  let A : Set OMA.Proof_mo_272639.J := {x | x.val < 1 / 2}
  let S : Set (OMA.Proof_mo_272639.J × OMA.Proof_mo_272639.J) := A ×ˢ A
  -- Define K n and f n
  let f : ℕ → (OMA.Proof_mo_272639.J × OMA.Proof_mo_272639.J) →
      (OMA.Proof_mo_272639.J × OMA.Proof_mo_272639.J) :=
    fun n => OMA.Proof_mo_272639.shear (q n : ℝ)
  let zeroJ : OMA.Proof_mo_272639.J := ⟨0, by norm_num, by norm_num⟩
  let K : ℕ → OMA.Proof_mo_272639.J → OMA.Proof_mo_272639.J := fun n x =>
    if h : ∃ p ∈ S, sig p.1.val p.2.val = enum n ∧
        Int.fract (p.1.val - (q n : ℝ) * p.2.val) = x.val
    then h.choose.2 else zeroJ
  -- Apply the hypothesis hall to K, f, S
  have hf_ok : ∀ n, Function.Bijective (f n) ∧
      MeasurePreserving (f n) OMA.Proof_mo_272639.μJ OMA.Proof_mo_272639.μJ :=
    fun n => ⟨OMA.Proof_mo_272639.shear_bijective _, OMA.Proof_mo_272639.measurePreserving_shear _⟩
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hS_meas : NullMeasurableSet S OMA.Proof_mo_272639.μJ :=
    (hA_meas.prod hA_meas).nullMeasurableSet
  have hS_cov : S ⊆ ⋃ n : ℕ, (f n) '' (Set.range (fun x : OMA.Proof_mo_272639.J => (x, K n x))) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hu1 : u.val < 1 / 2 := hu
    have hv1 : v.val < 1 / 2 := hv
    obtain ⟨n, hn⟩ := henum (sig u.val v.val)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    let x : OMA.Proof_mo_272639.J :=
      ⟨Int.fract (u.val - (q n : ℝ) * v.val), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hex : ∃ p ∈ S, sig p.1.val p.2.val = enum n ∧
        Int.fract (p.1.val - (q n : ℝ) * p.2.val) = x.val :=
      ⟨(u, v), ⟨hu, hv⟩, hn.symm, rfl⟩
    have hKeq : K n x = v := by
      dsimp only [K]
      rw [dif_pos hex]
      obtain ⟨hpS, hpsig, hpfrac⟩ := hex.choose_spec
      have hdiff : |(hex.choose.1.val - (q n : ℝ) * hex.choose.2.val) -
          (u.val - (q n : ℝ) * v.val)| < 1 := by
        have hq0 := hq_pos n
        have hq1 := hq_lt n
        have hu0 : 0 ≤ u.val := u.2.1
        have hv0 : 0 ≤ v.val := v.2.1
        have hp10 : 0 ≤ hex.choose.1.val := hex.choose.1.2.1
        have hp20 : 0 ≤ hex.choose.2.val := hex.choose.2.2.1
        have hp1 : hex.choose.1.val < 1 / 2 := hpS.1
        have hp2 : hex.choose.2.val < 1 / 2 := hpS.2
        have hqv1 : (q n : ℝ) * hex.choose.2.val < 1 / 2 := by nlinarith
        have hqv2 : (q n : ℝ) * v.val < 1 / 2 := by nlinarith
        have hqv10 : 0 ≤ (q n : ℝ) * hex.choose.2.val := by positivity
        have hqv20 : 0 ≤ (q n : ℝ) * v.val := by positivity
        rw [abs_lt]
        constructor <;> linarith
      have hlin : hex.choose.1.val - (q n : ℝ) * hex.choose.2.val =
          u.val - (q n : ℝ) * v.val :=
        OMA.Proof_mo_272639.fract_eq_implies_eq_of_abs_lt_one hpfrac hdiff
      have heqv := (hfib_inj n hpsig hn.symm hlin).2
      exact Subtype.ext heqv
    refine ⟨(x, K n x), ⟨x, rfl⟩, ?_⟩
    rw [hKeq]
    ext1
    · apply Subtype.ext
      have hxlt : x.val < 1 := Int.fract_lt_one _
      change (OMA.Proof_mo_272639.rot ((q n : ℝ) * v.val) x).val = u.val
      rw [OMA.Proof_mo_272639.rot_val_of_lt hxlt]
      have h1 : x.val + (q n : ℝ) * v.val =
          u.val - (⌊u.val - (q n : ℝ) * v.val⌋ : ℝ) := by
        dsimp [x]; rw [Int.fract]; ring
      rw [h1, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨u.2.1, by linarith⟩]
    · rfl
  have hμ0 : OMA.Proof_mo_272639.μJ S = 0 := hall K f hf_ok S hS_meas hS_cov
  have := OMA.Proof_mo_272639.sigmaFinite_mJ
  have hμS : OMA.Proof_mo_272639.μJ S = OMA.Proof_mo_272639.mJ A * OMA.Proof_mo_272639.mJ A :=
    Measure.prod_prod A A
  have hmA : OMA.Proof_mo_272639.mJ A = ENNReal.ofReal (1 / 2) := by
    rw [OMA.Proof_mo_272639.mJ_apply hA_meas]
    have hsub : (Subtype.val : OMA.Proof_mo_272639.J → ℝ) '' A = Ico (0 : ℝ) (1 / 2) := by
      ext r
      simp only [mem_image, mem_Ico, A, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, hx0, hx1⟩, hxlt, rfl⟩; exact ⟨hx0, hxlt⟩
      · rintro ⟨h0, h1⟩; exact ⟨⟨r, h0, by linarith⟩, h1, rfl⟩
    rw [hsub, Real.volume_Ico, sub_zero]
  rw [hμS, hmA] at hμ0
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hmul_pos : (0 : ENNReal) < ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) :=
    ENNReal.mul_pos hpos.ne' hpos.ne'
  exact hmul_pos.ne' hμ0
