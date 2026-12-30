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

public import LeanK6.Moduli.RootStacks.Atlases.Room

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

namespace Room

local notation "hm" => (Fact.out : 2 ≤ m)

def domain (r : ℕ) [NeZero r] (C D : Tree m) : Set (Labelled m r × (Index m → ℂ)) :=
  {p | p.1.proj ∈ C.vicinity ∧ p.1.proj ∈ D.vicinity ∧ ∀ i, p.2 i ≠ 0}

def sheet (r : ℕ) [NeZero r] (C D : Tree m) : Set (Room m r) :=
  {x | x.key = C ∧ x.base.tree = D}

variable (C D : Tree m)

omit [Fact (2 ≤ m)] in
theorem domain_open : IsOpen (domain r C D) := by
  have h : Continuous (Bundle.TotalSpace.proj : Labelled m r → Stable m r) :=
    Labelled.isCoveringMap.continuous
  let S := {t : Labelled m r × (Index m → ℂ) | ∀ i, t.2 i ≠ 0}
  have hs : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun ((continuous_apply i).comp continuous_snd) continuous_const
  exact (C.vicinity_open.preimage (h.comp (continuous_fst (Y:=Index m → ℂ)))).inter
    ((D.vicinity_open.preimage (h.comp (continuous_fst (Y:=Index m → ℂ)))).inter hs)

theorem sheet_open : IsOpen (sheet r C D) :=
  ((isOpen_discrete ({C} : Set (Label m))).preimage cont_key).inter
    ((isOpen_discrete ({D} : Set (Label m))).preimage (continuous_tree.comp cont_base))

variable (z : domain r C D)

def curveAt : RootCurve m r where
  tree := D
  base := forget z.val.1.proj
  mem := Tree.mem_locus.mpr z.property.2.1
  coeff i := Units.mk0 (changeAt hm C D (forget z.val.1.proj) i * z.val.2 i ^ r)
    (mul_ne_zero (change_ne hm (Tree.mem_locus.mpr z.property.1)
      (Tree.mem_locus.mpr z.property.2.1) i) (pow_ne_zero _ (z.property.2.2 i)))
  sectionVal i := localRoot C z.val.1.proj i / z.val.2 i
  power i := by
    dsimp only [Units.val_mk0]
    rw [mul_assoc,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ (z.property.2.2 i)),local_power z.property.1]
    exact change_section hm (Tree.mem_locus.mpr z.property.1) (Tree.mem_locus.mpr z.property.2.1) i

def unpack : Room m r where
  base := curveAt C D z
  label := z.val.1
  key := C
  mem := z.property.1
  iso := {
    eq := rfl
    scale := z.val.2
    ne := z.property.2.2
    linear := fun i => by
      change 1 * _ = changeAt hm D C (forget z.val.1.proj) i *
        (changeAt hm C D (forget z.val.1.proj) i * z.val.2 i ^ r)
      have d := Tree.mem_locus.mpr z.property.2.1
      rw [←mul_assoc,change_trans hm d (Tree.mem_locus.mpr z.property.1) d,change_self hm D d]
    sections := fun i => mul_div_cancel₀ _ (z.property.2.2 i) }

theorem unpack_cont : Continuous (unpack (r:=r) C D) := by
  have h : Continuous (fun t : domain r C D => t.val.1) := continuous_fst.comp continuous_subtypeVal
  have p := Labelled.isCoveringMap.continuous.comp h
  have f := quotient.continuous.comp p
  have a (i : Index m) : Continuous (fun t : domain r C D => t.val.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_subtypeVal)
  refine continuous _ (continuous_induced_rng.mpr ?_) h continuous_const a
  refine Continuous.prodMk continuous_const (f.prodMk (Continuous.prodMk (continuous_pi ?_)
    (continuous_pi ?_)))
  · intro i
    refine Continuous.mul (continuous_iff_continuousAt.mpr fun t => ?_) ((a i).pow r)
    exact (change_continuous hm (Tree.mem_locus.mpr t.property.1)
      (Tree.mem_locus.mpr t.property.2.1) i).comp_of_eq (f.continuousAt (x:=t)) rfl
  · intro i
    refine Continuous.div (continuous_iff_continuousAt.mpr fun t => ?_)
      (a i) (fun t => t.property.2.2 i)
    exact (local_continuous t.property.1 i).comp_of_eq (p.continuousAt (x:=t)) rfl

theorem mem_other (x : Room m r) : x.label.proj ∈ x.base.tree.vicinity := by
  have b : x.base.base = forget x.label.proj := x.iso.eq
  exact Tree.mem_locus.mp (b ▸ x.base.mem)

def pack (x : sheet r C D) : domain r C D :=
  ⟨(x.val.label,x.val.iso.scale),(congrArg (fun B : Tree m => x.val.label.proj ∈ B.vicinity) x.property.1).mp x.val.mem,
    (congrArg (fun B : Tree m => x.val.label.proj ∈ B.vicinity) x.property.2).mp (mem_other x.val),x.val.iso.ne⟩

theorem equal {x y : Room m r} (a : x.key = y.key) (b : x.base.tree = y.base.tree)
    (c : x.label = y.label) (d : x.iso.scale = y.iso.scale) : x = y := by
  obtain ⟨⟨A,u,h,f,t,w⟩,p,C,hp,i⟩ := x
  obtain ⟨⟨B,v,k,g,s,z⟩,q,D,hq,j⟩ := y
  change C = D at a
  change A = B at b
  change p = q at c
  subst D B q
  have e : v = u := j.eq.trans i.eq.symm
  subst v
  change i.scale = j.scale at d
  have l : f = g := by
    funext n
    apply Units.ext
    apply mul_left_cancel₀ (change_ne hm ((show u = forget p.proj from i.eq) ▸ h : forget p.proj ∈ A.locus)
      (Tree.mem_locus.mpr hp) n)
    exact (i.linear n).symm.trans
      ((congrArg (fun r' : Index m → ℂ => (↑((standard hp).coeff n) : ℂ) * r' n ^ r) d).trans
        (j.linear n))
  have a' : t = s := by
    funext n
    apply mul_left_cancel₀ (i.ne n)
    exact (i.sections n).trans ((j.sections n).symm.trans (congrArg (fun g' => g' * s n)
      (congrFun d.symm n)))
  subst g s
  have eq := Arrow.ext (f:=i) (g:=j) (congrFun d)
  subst j
  rfl

def coordinates : sheet r C D ≃ₜ domain r C D where
  toFun := pack C D
  invFun z := ⟨unpack C D z,rfl,rfl⟩
  left_inv x := Subtype.ext (equal x.property.1.symm x.property.2.symm rfl rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := ((cont_label.comp continuous_subtypeVal).prodMk
    (continuous_pi fun i => (cont_iso i).comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (unpack_cont C D).subtype_mk _

end Room

end LeanK6.Divisibility.RootSpace
end

