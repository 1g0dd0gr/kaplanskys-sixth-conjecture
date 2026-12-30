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

public import LeanK6.Rigidity.Cohomology.DirectImage
public import Mathlib.Tactic.Abel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, lines 825–841. The cocycle of local lifts of a section of
`coker i`. No acyclicity of the open cover or its intersections is needed.
The covers on X used below come from neighborhoods on Y, as required
for testing loops supported in arbitrarily small such neighborhoods.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X Y A : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Pair (F : Sh X) (U : A → Opens X) :=
  ∀ a b : A, Sec F (U a ⊓ U b)

def Closed (F : Sh X) (U : A → Opens X) (c : Pair F U) : Prop :=
  ∀ (a b d : A) (V : Opens X) (ha : V ≤ U a) (hb : V ≤ U b) (hd : V ≤ U d),
    res F (le_inf ha hb) (c a b) + res F (le_inf hb hd) (c b d) =
      res F (le_inf ha hd) (c a d)

def Coboundary (F : Sh X) (U : A → Opens X) (c : Pair F U) : Prop :=
  ∃ v : ∀ a : A, Sec F (U a), ∀ a b,
    c a b = res F inf_le_left (v a) - res F inf_le_right (v b)

variable {F I : Sh X} (i : F ⟶ I) [Mono i] {U : A → Opens X}

def Represents (u : ∀ a : A, Sec I (U a)) (c : Pair F U) : Prop :=
  ∀ a b, i.hom.app (op (U a ⊓ U b)) (c a b) =
    res I inf_le_left (u a) - res I inf_le_right (u b)

theorem exists_changes (t : Global (cokernel i)) (u : ∀ a : A, Sec I (U a))
    (hu : ∀ a, (cokernel.π i).hom.app (op (U a)) (u a) = res (cokernel i) le_top t) :
    ∃ c : Pair F U, Represents i u c := by
  have h (a b : A) :
      (cokernel.π i).hom.app (op (U a ⊓ U b))
        (res I inf_le_left (u a) - res I inf_le_right (u b)) = 0 := by
    rw [map_sub, ← res_map, ← res_map, hu, hu, res_res, res_res, sub_self]
  have a (a b : A) : ∃ v : Sec F (U a ⊓ U b),
      i.hom.app (op (U a ⊓ U b)) v = res I inf_le_left (u a) - res I inf_le_right (u b) :=
    exact_sections (cokernelExact i) _ _ (h a b)
  choose c hc using a
  exact ⟨c, hc⟩

theorem changes_closed {u : ∀ a : A, Sec I (U a)} {c : Pair F U}
    (hc : Represents i u c) : Closed F U c := by
  intro a b d V ha hb hd
  apply mono_sections i V
  rw [map_add, ← res_map, ← res_map, ← res_map, hc, hc, hc]
  simp only [map_sub, res_res, sub_add_sub_cancel]

theorem lift_of_coboundary (cover : ⊤ ≤ iSup U) (t : Global (cokernel i))
    {u : ∀ a : A, Sec I (U a)}
    (hu : ∀ a, (cokernel.π i).hom.app (op (U a)) (u a) = res (cokernel i) le_top t)
    {c : Pair F U} (hc : Represents i u c) (hv : Coboundary F U c) :
    ∃ s : Global I, (cokernel.π i).hom.app (op ⊤) s = t := by
  obtain ⟨v, hv⟩ := hv
  let w (a : A) : Sec I (U a) := u a - i.hom.app (op (U a)) (v a)
  have hw : TopCat.Presheaf.IsCompatible (X := TopCat.of X) I.obj U w := by
    intro a b
    change res I inf_le_left (w a) = res I inf_le_right (w b)
    have h := hc a b
    rw [hv, map_sub, ← res_map, ← res_map] at h
    unfold w
    rw [map_sub, map_sub]
    rw [← sub_eq_zero]
    calc
      _ = (res I inf_le_left (u a) - res I inf_le_right (u b)) -
          (res I inf_le_left (i.hom.app _ (v a)) - res I inf_le_right (i.hom.app _ (v b))) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X)
    (C := AddCommGrpCat.{u}) I U ⊤ (fun _ => homOfLE le_top) cover w hw
  refine ⟨s, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) (C := AddCommGrpCat.{u})
    (cokernel i : Sh X) U ⊤ (fun _ => homOfLE le_top) cover
  intro a
  have e : res I le_top s = w a := hs a
  change res (cokernel i) (U := U a) le_top ((cokernel.π i).hom.app (op ⊤) s) =
    res (cokernel i) (U := U a) le_top t
  rw [res_map, e]
  unfold w
  have hz : (cokernel.π i).hom.app (op (U a)) (i.hom.app (op (U a)) (v a)) = 0 :=
    ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.app (op (U a))) (cokernel.condition i)) (v a)
  rw [map_sub, hz, sub_zero, hu]

variable (j : C(X, Y))

theorem vanishing_of_changes
    (split : ∀ (W : Y → Opens Y), (∀ y, y ∈ W y) →
      ∀ c : Pair F (fun y => pre j (W y)),
        Closed F _ c → Coboundary F _ c) :
    Subsingleton (First ((push j).obj F)) := by
  let f := Injective.ι F
  have zero (a : First ((push j).obj F)) : a = 0 := by
    apply leray_injective j f
    obtain ⟨t, ht, loc⟩ := leray_local j f a
    rw [map_zero, ← ht, boundary_eq_zero_iff]
    choose W hW u hu using loc
    let U (y : Y) := pre j (W y)
    have cov : ⊤ ≤ iSup U := by
      intro x _
      exact Opens.mem_iSup.mpr ⟨j x, hW (j x)⟩
    obtain ⟨c, hc⟩ := exists_changes f (U := U) t u hu
    exact lift_of_coboundary f cov t hu hc (split W hW c (changes_closed f hc))
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩


end LeanK6.PeriodMaps.Sphere.Geo.Derived
