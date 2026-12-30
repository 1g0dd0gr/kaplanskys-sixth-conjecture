/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.Cabling.Edges
public import LeanK6.ColoredSpheres.Cabling.Corners
public import LeanK6.Rigidity.PeriodMaps.RawIncidence

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000

/-! §§4.2–4.3. The rows of the four- and five-pointed spheres read along
the real chambers. The rotation interchanges the ends of the
associativity interval, and the sides of the pentagon are the clutchings
at ea, ab, bc, cd and de. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids DiskBraids.Cable
open Harmonic

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type*} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  {h : Theory} {M : TwistedSpheres h r} (K : RealChambers M)
  (sem : Semisimple (u.T.comp D.disk))

/-- §4.2. The four-pointed rows along the associativity interval. -/
def centralRows : TrackRows law 3 (Four.Framed r) unitInterval :=
  wordRows D M 3 (by omega) (fourGroup r) K.chamber (K.chamber 0) sem

/-- §4.3. The five-pointed rows on the closed real chamber. -/
def fiveRows : TrackRows law 4 (Twisted 4 r) Point :=
  wordRows D M 4 (by omega) (MulEquiv.refl _) K.pentagon (K.pentagon x₀) sem

theorem word_last {m : ℕ} {i : (pieces C T m).index} (hi : hits C T m (tally p) i) :
    cut C T m i (m+1) = p.length := (cut_last C T m i).trans (hit_length m hi)

theorem word_le {m : ℕ} {i : (pieces C T m).index} (hi : hits C T m (tally p) i) (x : ℕ)
    (hx : x ≤ m+1) : cut C T m i x ≤ p.length := by
  rw [← word_last hi]
  exact cut_mono C T m i hx le_rfl

theorem wordBand_geo {m : ℕ} {i : (pieces C T m).index} (hi : hits C T m (tally p) i) {x y : ℕ}
    (hxy : x < y) (hy : y ≤ m) :
    wordBand m hi (geo r m x y) = geo r p.length (cut C T m i x) (cut C T m i y) :=
  band_geo _ hxy hy

/-- §4.2. The marking rotation of a four-pointed row. -/
def centralRotation (i : (pieces C T 3).index) (hi : hits C T 3 (tally p) i) :
    TrackEdge (centralRows D K sem) (centralRows D K sem) (cycle C T i) i (cycle_hits C T i hi) hi
      (RotationTrack C T 2 i p.length) standard.symm standard :=
  wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (fourGroup r) K.chamber
    (K.chamber 0) sem (cycle_hits C T i hi) hi ⟨turnFour r,K.rot,K.rot_act⟩ K.rot_alg _ _ _
    (by
      intro v hv d
      have e : ((D.at d).comp ((conjDisk r v).comp (wordBand 3 hi))).comp (turnFour r) =
          (D.at d).comp (wordBand 3 (cycle_hits C T i hi)) := by
        apply hom_ext
        intro x y hxy hy
        change _ = D.at d (wordBand 3 (cycle_hits C T i hi) (geo r 3 x y))
        rw [wordBand_geo (cycle_hits C T i hi) hxy hy]
        exact D.turn d (cut C T 3 (cycle C T i)) (cut_zero C T 3 _)
          (word_last (cycle_hits C T i hi)) (word_le (cycle_hits C T i hi))
          ((D.at d).comp ((conjDisk r v).comp (wordBand 3 hi)))
          (fun x y hxy hy => congrArg (D.at d) (rotation_geo 2 hi hv hxy hy)) x y hxy hy
      exact fun g => DFunLike.congr_fun e g)
    (fun z => K.chamber_rot z)

section Sides

/-- The joined lists l and l+1 as one mark of a sphere with one mark less. -/
theorem merge_band (m l : ℕ) (hl : l ≤ m) {i : (pieces C T (m+1)).index}
    (hi : hits C T (m+1) (tally p) i) (hM : hits C T m (tally p) (RibbonOperators.adjIndex C T m i l)) :
    (wordBand (m+1) hi).comp (band r (skip_cuts m (l+1))) = wordBand (r := r) m hM := by
  apply band_unique
  intro x y hxy hy
  have s := skip_cuts m (l+1)
  rw [MonoidHom.comp_apply,band_geo s hxy hy,wordBand,
    band_geo _ (s.mono x y hxy hy) ((s.le hy le_rfl).trans s.last),
    cut_adj C T m i l hl x (by omega),cut_adj C T m i l hl y (by omega)]

variable (M) in
abbrev outerSide (a : ℕ) (ha : a < 3) : Cover.Map (M.cover 3) (M.cover 4) :=
  (M.clutch (t := 3) (s := 2) (n := 4) (a := a) (by omega) ha (by omega)).comp
    (Cover.left (M.cover 3) (M.cover 2) M.point)

variable (M) in
abbrev innerSide (a : ℕ) (ha : a < 2) : Cover.Map (M.cover 3) (M.cover 4) :=
  (M.clutch (t := 2) (s := 3) (n := 4) (a := a) (by omega) ha (by omega)).comp
    (Cover.right (M.cover 2) (M.cover 3) M.point)

theorem outerSide_alg (a : ℕ) (ha : a < 3) :
    h.Alg (M.str 3 (by omega)) (M.str 4 (by omega)) (outerSide M a ha) :=
  h.comp (h.alg_left (M.str 3 (by omega)) (M.str 2 le_rfl) M.point)
    (M.glue_alg (by omega) ha (by omega) le_rfl (by omega))

theorem innerSide_alg (a : ℕ) (ha : a < 2) :
    h.Alg (M.str 3 (by omega)) (M.str 4 (by omega)) (innerSide M a ha) :=
  h.comp (h.alg_right (M.str 2 le_rfl) (M.str 3 (by omega)) M.point)
    (M.glue_alg (by omega) ha le_rfl (by omega) (by omega))

theorem outerSide_hom (a : ℕ) (ha : a < 3) :
    (outerSide M a ha).hom = band r (skip_cuts 3 (a+1)) := by
  change (clutchHom r (t := 3) (s := 2) (n := 4) (a := a) _ ha _).comp (MonoidHom.inl _ _) = _
  rw [clutch_inl]
  apply band_unique
  intro x y hxy hy
  have k (x : ℕ) : outerCut a 2 x = skip (a+1) x := by
    unfold outerCut skip
    split_ifs <;> omega
  rw [outer_geo _ _ _ hxy hy,k,k]

theorem innerSide_geo (a : ℕ) (ha : a < 2) {x y : ℕ} (hxy : x < y) (hy : y ≤ 3) :
    (innerSide M a ha).hom (geo r 3 x y) = geo r 4 (a+x) (a+y) := by
  have e : (innerSide M a ha).hom = innerHom r (t := 2) (s := 3) (n := 4) (by omega) ha := by
    change (clutchHom r (t := 2) (s := 3) (n := 4) (a := a) _ ha (by omega)).comp
      (MonoidHom.inr _ _) = _
    rw [clutch_inr]
  rw [e,inner_geo _ _ hxy hy]

theorem innerSide_hom : (innerSide M 0 (by omega)).hom = band r (skip_cuts 3 4) := by
  apply band_unique
  intro x y hxy hy
  rw [innerSide_geo 0 _ hxy hy,skip,skip,ite_eq_left (by omega),ite_eq_left (by omega),
    Nat.zero_add,Nat.zero_add]

variable (i : (pieces C T 4).index) (hi : hits C T 4 (tally p) i)

theorem side_key (l : ℕ) (hl : l ≤ 3) (hM : hits C T 3 (tally p) (RibbonOperators.adjIndex C T 3 i l))
    (f : Cover.Map (M.cover 3) (M.cover 4)) (hf : f.hom = band r (skip_cuts 3 (l+1)))
    (d : Disk p.length) (g : Twisted 3 r) :
    D.at d (conjDisk r 1 (wordBand 4 hi (f.hom g))) = D.at d (wordBand 3 hM g) := by
  rw [conjDisk_one,hf]
  exact congrArg (D.at d) (DFunLike.congr_fun (merge_band (r := r) 3 l hl hi hM) g)

/-- §4.3. The side at de: the outer list comes to the front. -/
theorem last_key (v : Disk p.length) (hv : RotationTrack C T 3 i p.length v)
    (hM : hits C T 3 (tally p) (RibbonOperators.adjIndex C T 3 (RibbonOperators.shiftRows C T 3 i) 0))
    (d : Disk p.length) (g : Twisted 3 r) :
    D.at d (conjDisk r v (wordBand 4 hi ((innerSide M 1 (by omega)).hom (turnFour r g)))) =
      D.at d (wordBand 3 hM g) := by
  have e : ((D.at d).comp ((conjDisk r v).comp ((wordBand 4 hi).comp
      (innerSide M 1 (by omega)).hom))).comp (turnFour r) = (D.at d).comp (wordBand 3 hM) := by
    apply hom_ext
    intro x y hxy hy
    change _ = D.at d (wordBand 3 hM (geo r 3 x y))
    rw [wordBand_geo hM hxy hy]
    refine D.turn d (cut C T 3 (RibbonOperators.adjIndex C T 3 (RibbonOperators.shiftRows C T 3 i) 0)) (cut_zero C T 3 _)
      (word_last hM) (word_le hM) ((D.at d).comp ((conjDisk r v).comp ((wordBand 4 hi).comp
        (innerSide M 1 (by omega)).hom))) (fun x y hxy hy => ?_) x y hxy hy
    change D.at d (conjDisk r v (wordBand 4 hi ((innerSide M 1 (by omega)).hom (geo r 3 x y)))) = _
    rw [innerSide_geo 1 _ hxy hy,rotation_geo 3 hi hv (by omega) (by omega),
      cut_adj C T 3 _ 0 (by omega) (x+1) (by omega),cut_adj C T 3 _ 0 (by omega) (y+1) (by omega),
      skip,skip,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_comm 1 x,Nat.add_comm 1 y]
  exact DFunLike.congr_fun e g

/-- §4.3. The five sides of the pentagon. -/
def centralSides (b : Fin 5) :
    TrackEdge (centralRows D K sem) (fiveRows D K sem) (RibbonOperators.merge C T i b) i (merge_hits C T i hi b) hi
      (GlueTrack C T i b p.length) (parameter b) (road b).2.2 :=
  match b with
  | 0 => wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (MulEquiv.refl _)
      K.pentagon (K.pentagon x₀) sem (merge_hits C T i hi 0) hi (outerSide M 0 (by omega))
      (outerSide_alg 0 _) _ _ _ (by
        rintro v (rfl : v = 1) d g
        exact side_key D i hi 0 (by omega) (merge_hits C T i hi 0) _ (outerSide_hom 0 _) d g)
      (fun z => (K.side_ea z).symm)
  | 1 => wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (MulEquiv.refl _)
      K.pentagon (K.pentagon x₀) sem (merge_hits C T i hi 1) hi (outerSide M 1 (by omega))
      (outerSide_alg 1 _) _ _ _ (by
        rintro v (rfl : v = 1) d g
        exact side_key D i hi 1 (by omega) (merge_hits C T i hi 1) _ (outerSide_hom 1 _) d g)
      (fun z => (K.side_ab z).symm)
  | 2 => wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (MulEquiv.refl _)
      K.pentagon (K.pentagon x₀) sem (merge_hits C T i hi 2) hi (outerSide M 2 (by omega))
      (outerSide_alg 2 _) _ _ _ (by
        rintro v (rfl : v = 1) d g
        exact side_key D i hi 2 (by omega) (merge_hits C T i hi 2) _ (outerSide_hom 2 _) d g)
      (fun z => (K.side_bc z).symm)
  | 3 => wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (MulEquiv.refl _)
      K.pentagon (K.pentagon x₀) sem (merge_hits C T i hi 3) hi (innerSide M 0 (by omega))
      (innerSide_alg 0 _) _ _ _ (by
        rintro v (rfl : v = 1) d g
        exact side_key D i hi 3 (by omega) (merge_hits C T i hi 3) _ innerSide_hom d g)
      (fun z => (K.side_cd z).symm)
  | 4 => wordEdge D M (by omega) (by omega) (fourGroup r) K.chamber (K.chamber 0) (MulEquiv.refl _)
      K.pentagon (K.pentagon x₀) sem (merge_hits C T i hi 4) hi
      ((innerSide M 1 (by omega)).comp ⟨turnFour r,K.rot,K.rot_act⟩)
      (h.comp K.rot_alg (innerSide_alg 1 _)) _ _ _ (by
        intro v hv d g
        exact last_key D i hi v hv (merge_hits C T i hi 4) d g)
      (fun z => (K.side_de z).symm)

end Sides
end LeanK6.PeriodMaps.Family
end
