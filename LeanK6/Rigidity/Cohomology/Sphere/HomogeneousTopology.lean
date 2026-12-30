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

public import LeanK6.Rigidity.Cohomology.Sphere.HomogeneousMatching
public import LeanK6.Rigidity.Cohomology.Sphere.Homogeneous

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude Topology
open scoped Classical

variable {n m : ℕ}
local instance : Setoid (HomFrames m) := homogeneousSetoid m

def PoleCover (m : ℕ) : Prop :=
  ∀ v : HomFrames m, ∃ c : ℂ, ∀ i, ((Fractional.shift c).linear (V v i)).2 ≠ 0

theorem poleCover (m : ℕ) : PoleCover m := by
  intro v
  let z (i : Fin m) : Fin 2 → ℂ := ![(V v i).1,(V v i).2]
  have hz (i : Fin m) : z i ≠ 0 := by
    intro h
    apply v.1.property.1 i
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  obtain ⟨c,hc⟩ := Geo.FractionalLinear.exists_homogeneous_slope z hz
  refine ⟨c,fun i => ?_⟩
  change 1 * (V v i).1 + c * (V v i).2 ≠ 0
  simpa [z] using hc i

theorem shift_det (c : ℂ) : (Fractional.shift c).det = 1 := by
  simp [Fractional.shift,Fractional.det]

def homNormalize (cover : PoleCover (n+3)) (v : HomFrames (n+3)) : F n :=
  norm (read (Fractional.shift (cover v).choose)
    (by rw [shift_det]; exact one_ne_zero) ⟨v,(cover v).choose_spec⟩)

theorem homNormalize_equiv (cover : PoleCover (n+3)) (v : HomFrames (n+3)) :
    Equivalent v (ofAffine (read (Fractional.shift (cover v).choose)
      (by rw [shift_det]; exact one_ne_zero) ⟨v,(cover v).choose_spec⟩)) :=
  read_equivalent .. 

theorem homNormalize_read (cover : PoleCover (n+3)) (M : Fractional) (h : M.det ≠ 0)
    (v : HomDomain (m:=n+3) M) : homNormalize cover v.val = norm (read M h v) :=
  hom_norm_iff.mpr <| (homNormalize_equiv cover v.val).symm.trans (read_equivalent M h v)

theorem homNormalize_iff (cover : PoleCover (n+3)) (v w : HomFrames (n+3)) :
    homNormalize cover v = homNormalize cover w ↔ Equivalent v w := by
  change norm _ = norm _ ↔ _
  rw [hom_norm_iff]
  exact ⟨fun h => (homNormalize_equiv cover v).trans
    (h.trans (homNormalize_equiv cover w).symm), fun h =>
    (homNormalize_equiv cover v).symm.trans (h.trans (homNormalize_equiv cover w))⟩

theorem homNormalize_affine (cover : PoleCover (n+3)) (x : Ordered (n+3)) :
    homNormalize cover (ofAffine x) = norm x :=
  hom_norm_iff.mpr (homNormalize_equiv cover (ofAffine x)).symm

theorem ofAffine_cont : Continuous (ofAffine (m:=m)) :=
  continuous_subtypeVal.comp (homify_cont.comp (continuous_id.prodMk continuous_const))

theorem homDomain_open (M : Fractional) :
    IsOpen {v : HomFrames m | ∀ i, (M.linear (V v i)).2 ≠ 0} := by
  rw [show {v : HomFrames m | ∀ i, (M.linear (V v i)).2 ≠ 0} =
    ⋂ i, {v : HomFrames m | (M.linear (V v i)).2 ≠ 0} by ext v; simp]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_snd.comp (M.linear_cont.comp (V_cont i))) continuous_const

theorem homNormalize_cont (cover : PoleCover (n+3)) : Continuous (homNormalize cover) := by
  rw [continuous_iff_continuousAt]
  intro v
  let c := (cover v).choose
  let M := Fractional.shift c
  have h : M.det ≠ 0 := by simp [M,shift_det]
  let w : HomDomain (m:=n+3) M := ⟨v,(cover v).choose_spec⟩
  change ContinuousAt (homNormalize cover) w.val
  apply (homDomain_open (m:=n+3) M).isOpenEmbedding_subtypeVal.continuousAt_iff.mp
  change ContinuousAt (homNormalize cover ∘ (Subtype.val : HomDomain (m:=n+3) M → _)) w
  rw [show homNormalize cover ∘ (Subtype.val : HomDomain (m:=n+3) M → _) =
    norm ∘ read M h by funext x; exact homNormalize_read cover M h x]
  exact (norm_cont.comp (read_cont M h)).continuousAt

theorem homNormalize_quotient (cover : PoleCover (n+3)) :
    IsQuotientMap (homNormalize cover) := by
  apply IsQuotientMap.of_comp ofAffine_cont (homNormalize_cont cover)
  rw [show homNormalize cover ∘ ofAffine = normalize n by funext x; exact homNormalize_affine cover x]
  exact normalize_quotient

def normalizeClass (cover : PoleCover (n+3)) : Homogeneous (n+3) → F n :=
  Quotient.lift (homNormalize cover) (fun x y h => (homNormalize_iff cover x y).mpr h)

theorem normalizeClass_apply (cover : PoleCover (n+3)) (v : HomFrames (n+3)) :
    normalizeClass cover (Quotient.mk' v) = homNormalize cover v := rfl

theorem normalizeClass_bij (cover : PoleCover (n+3)) : Function.Bijective (normalizeClass cover) := by
  constructor
  · intro v w
    induction v using Quotient.inductionOn' with
    | _ x =>
      induction w using Quotient.inductionOn' with
      | _ y =>
        intro h
        exact Quotient.sound ((homNormalize_iff cover x y).mp h)
  · intro y
    obtain ⟨v,h⟩ := (homNormalize_quotient cover).surjective y
    exact ⟨Quotient.mk' v,h⟩

theorem normalizeClass_cont (cover : PoleCover (n+3)) : Continuous (normalizeClass cover) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (homNormalize_cont cover)

theorem normalizeClass_open (cover : PoleCover (n+3)) : IsOpenMap (normalizeClass cover) := by
  intro s hs
  apply (homNormalize_quotient cover).isOpen_preimage.mp
  rw [show (homNormalize cover) ⁻¹' (normalizeClass cover '' s) =
    (Quotient.mk' : HomFrames (n+3) → Homogeneous (n+3)) ⁻¹' s by
      change (Quotient.mk' : HomFrames (n+3) → Homogeneous (n+3)) ⁻¹'
        ((normalizeClass cover) ⁻¹' (normalizeClass cover '' s)) = _
      rw [Set.preimage_image_eq s (normalizeClass_bij cover).injective]]
  exact hs.preimage isQuotientMap_quotient_mk'.continuous

def homogeneousHomeo (cover : PoleCover (n+3)) : Homogeneous (n+3) ≃ₜ F n :=
  (Equiv.ofBijective (normalizeClass cover) (normalizeClass_bij cover)).toHomeomorphOfContinuousOpen
    (normalizeClass_cont cover) (normalizeClass_open cover)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
