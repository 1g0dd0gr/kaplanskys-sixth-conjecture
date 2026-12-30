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

public import LeanK6.Rigidity.Cohomology.Resolution
public import LeanK6.Rigidity.Cohomology.Components

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Open restriction of sheaf resolutions. Sections of a restricted sheaf
on an open are its sections on the corresponding image. Consequently
the restricted flabby resolution computes the same higher groups there.
-/

noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open TopologicalSpace Topology Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 50000
set_option synthInstance.maxSize 800
set_option maxRecDepth 5000

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (j : C(X, Y)) (hj : IsOpenEmbedding j)

abbrev imageOpen (U : Opens X) : Opens Y :=
  (IsOpenMap.functor (f := TopCat.ofHom j) hj.isOpenMap).obj U

/-- Restriction through an open embedding. -/
abbrev restrict : Sh Y ⥤ Sh X := by
  have h : IsOpenEmbedding (TopCat.ofHom j) := hj
  letI := h.functor_isContinuous
  exact h.isOpenMap.functor.sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

scoped instance restrictZero : (restrict j hj).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

variable {F G : Sh Y} (f : F ⟶ G)

theorem restrict_mono [Mono f] : Mono ((restrict j hj).map f) :=
  mono_of_sections _ (fun U => mono_sections f (imageOpen j hj U))

theorem pre_image_le {U : Opens X} {V : Opens Y} (h : V ≤ imageOpen j hj U) :
    pre j V ≤ U := by
  intro x hx
  obtain ⟨x', hx', e⟩ := h hx
  exact hj.injective e ▸ hx'

theorem image_pre_le (V : Opens Y) : imageOpen j hj (pre j V) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem restrict_epi [Epi f] : Epi ((restrict j hj).map f) := by
  apply epi_of_lifts
  intro U t x hx
  obtain ⟨V, hv, h, s, e⟩ := epi_local_lift f (V := imageOpen j hj U) t (j x) ⟨x, hx, rfl⟩
  refine ⟨pre j V, hv, pre_image_le j hj h, res F (image_pre_le j hj V) s, ?_⟩
  change f.hom.app (op (imageOpen j hj (pre j V))) _ =
    res G ((image_pre_le j hj V).trans h) t
  rw [← res_map, e, res_res]

theorem restrict_short {S : ShortComplex (Sh Y)} (h : S.ShortExact) :
    (S.map (restrict j hj)).ShortExact := by
  have := h.mono_f
  have := h.epi_g
  apply ShortComplex.ShortExact.mk' _ (restrict_mono j hj S.f) (restrict_epi j hj S.g)
  apply exact_of_sections
  exact fun U t e => exact_sections h (imageOpen j hj U) t e

theorem restrict_flabby {F : Sh Y} (h : Flabby F) : Flabby ((restrict j hj).obj F) :=
  fun U V k => h (show imageOpen j hj U ≤ imageOpen j hj V from Set.image_mono k)

def FlabbySteps.restrictTo (R : FlabbySteps Y) : FlabbySteps X where
  Z n := (restrict j hj).obj (R.Z n)
  B n := (restrict j hj).obj (R.B n)
  i n := (restrict j hj).map (R.i n)
  p n := (restrict j hj).map (R.p n)
  zero n := by rw [← Functor.map_comp, R.zero, Functor.map_zero]
  short n := restrict_short j hj (R.short n)
  flabby n := restrict_flabby j hj (R.flabby n)

/-- Positive-degree vanishing transfers exactly along open charts. -/
theorem acyclic_restrict (F : Sh Y) (U : Opens X) (n : ℕ) :
    AcyclicOn ((restrict j hj).obj F) U n ↔ AcyclicOn F (imageOpen j hj U) n := by
  let R := FlabbySteps.ofInjectives (InjectiveResolution.of F)
  exact ((R.restrictTo j hj).acyclic_iff U n).trans
    (R.acyclic_iff (imageOpen j hj U) n).symm


theorem pre_image_open (U : Opens X) : pre j (imageOpen j hj U) = U :=
  le_antisymm (pre_image_le j hj le_rfl) (fun x hx => ⟨x, hx, rfl⟩)

theorem pre_image_mono {U W : Opens X} (h : U ≤ W) :
    pre j (imageOpen j hj U) ≤ pre j (imageOpen j hj W) :=
  (pre_image_open j hj U).le.trans (h.trans (pre_image_open j hj W).ge)

/-- The restriction of the direct image is canonically the original
sheaf on the open part. -/
def restrictPush (F : Sh X) : (restrict j hj).obj ((push j).obj F) ≅ F where
  hom := components _ _ (fun U => res F (pre_image_open j hj U).ge) (by
    intro U W h s
    change res F (pre_image_open j hj U).ge (res F (pre_image_mono j hj h) s) =
      res F h (res F (pre_image_open j hj W).ge s)
    rw [res_res, res_res])
  inv := components _ _ (fun U => res F (pre_image_open j hj U).le) (by
    intro U W h s
    change res F (pre_image_open j hj U).le (res F h s) =
      res F (pre_image_mono j hj h) (res F (pre_image_open j hj W).le s)
    rw [res_res, res_res])
  hom_inv_id := by
    apply eq_of_components
    intro U s
    change res F (pre_image_open j hj U).le (res F (pre_image_open j hj U).ge s) = s
    rw [res_res]
    exact res_id F s
  inv_hom_id := by
    apply eq_of_components
    intro U s
    change res F (pre_image_open j hj U).ge (res F (pre_image_open j hj U).le s) = s
    rw [res_res]
    exact res_id F s


/-- Restrict a section on the ambient open to its intersection with the
embedded open subspace. -/
def toOpenImage (G : Sh Y) : G ⟶ (push j).obj ((restrict j hj).obj G) :=
  components _ _ (fun U => res G (image_pre_le j hj U)) (by
    intro U W h s
    have k : imageOpen j hj (pre j U) ≤ imageOpen j hj (pre j W) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩
    change res G (image_pre_le j hj U) (res G h s) =
      res G k (res G (image_pre_le j hj W) s)
    rw [res_res, res_res])

theorem res_bijective_eq (F : Sh X) {U W : Opens X} (h : U ≤ W) (e : U = W) :
    Function.Bijective (res F h) := by
  subst W
  constructor
  · intro a b e
    exact (res_id F a).symm.trans (e.trans (res_id F b))
  · exact fun a => ⟨a, res_id F a⟩

theorem toOpenImage_iso (G : Sh Y)
    (h : ∀ U : Opens Y, Function.Bijective (res G (image_pre_le j hj U))) :
    IsIso (toOpenImage j hj G) := by
  have m : Mono (toOpenImage j hj G) := mono_of_sections _ fun U => (h U).injective
  have e : Epi (toOpenImage j hj G) := by
    apply epi_of_lifts
    intro U t y hy
    obtain ⟨s, hs⟩ := (h U).surjective t
    refine ⟨U, hy, le_rfl, s, ?_⟩
    rw [res_id]
    exact hs
  exact isIso_of_mono_of_epi _

end LeanK6.PeriodMaps.Sphere.Geo.Derived
