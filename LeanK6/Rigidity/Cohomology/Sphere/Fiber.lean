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

public import LeanK6.Rigidity.Cohomology.Sphere.Representation
public import LeanK6.Rigidity.Cohomology.Sphere.Ordered

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

section
variable {α G k V:Type*} [Group G] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  (p:List α) (r:ℕ) [NeZero r] (f:FramedLifts.Γ p→*G)

abbrev aroundSet := f '' tested p
abbrev relations := OrderedPowers.colored (aroundSet p f) r
abbrev collapse := QuotientGroup.mk' (relations p r f)
abbrev toRoot := (collapse p r f).comp f

theorem all_power : OrderedPowers.colored (allTurns p) r ≤ (toRoot p r f).ker:=by
  rw [←same_relations]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t,ht,rfl⟩
  apply MonoidHom.mem_ker.mpr
  change collapse p r f (f (t ^ r)) = 1
  rw [map_pow]
  exact (QuotientGroup.eq_one_iff (f t ^r)).mpr
    (OrderedPowers.relation _ r (Set.mem_image_of_mem f ht))

theorem orbit_rigid (onto:Function.Surjective f)
    (Φ:(G ⧸ relations p r f)→*Module.End k V)
    (ψ:ColoredRoot p r→*Module.End k V) (rigid:Rigid ψ)
    (braid_eq:∀b,Φ (toRoot p r f (braid p b))=ψ (b:ColoredRoot p r))
    (frame_eq:∀z,Φ (toRoot p r f (wind p z))=1) :
    Rigid Φ:=by
  intro c e
  let a:=c.pull (toRoot p r f)
  have sub:OrderedPowers.colored (allTurns p) r ≤ a.kernel:=by
    intro g hg
    have m:=MonoidHom.mem_ker.mp (all_power p r f hg)
    rw [a.mem_kernel]
    change c.T (toRoot p r f g) = 1 ∧ c.b (toRoot p r f g)=0
    rw [m,map_one,c.b_one]
    exact ⟨rfl,rfl⟩
  have ht (b) (hb:b∈turns p) : b^r∈(a.pull (braid p)).kernel:=by
    rw [Period.mem_kernel]
    change a.T (braid p (b^r)) = 1 ∧ a.b (braid p (b^r))=0
    rw [map_pow]
    exact (a.mem_kernel _).mp (sub (OrderedPowers.relation _ _ (Or.inl ⟨b,hb,rfl⟩)))
  have kt:OrderedPowers.colored (turns p) r ≤ (a.pull (braid p)).kernel:=by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b,hb,rfl⟩
    exact ht b hb
  obtain ⟨d,da,db⟩:=(a.pull (braid p)).quotient _ kt
  have eq : d.T=ψ:=by
    apply MonoidHom.ext
    intro g
    obtain ⟨b,rfl⟩:=QuotientGroup.mk'_surjective _ g
    rw [QuotientGroup.mk'_apply,da]
    change c.T (toRoot p r f (braid p b))=_
    rw [e,braid_eq]
  obtain ⟨v,hv⟩:=rigid d eq
  have aw (z):a.T (wind p z)=1:=(DFunLike.congr_fun e _).trans (frame_eq z)
  have van (z):a.b (wind p z)=0:=by
    have hn:=wind_power p r (N:=a.kernel)
      (fun i=>sub (OrderedPowers.relation (allTurns p) _ (Or.inr (Set.mem_range_self i)))) z
    have H: a.b (wind p z ^ 1)=0 :=
      a.ramified_twist _ 1 r (NeZero.ne r) (by rw [pow_one,aw])
        ⟨0,by rw [map_zero,sub_zero]; exact ((a.mem_kernel _).mp hn).2⟩
    simpa only [pow_one] using! H
  refine ⟨v,fun g=>?_⟩
  have surj : Function.Surjective (toRoot p r f):=(QuotientGroup.mk'_surjective _).comp onto
  obtain ⟨u,rfl⟩:=surj g
  obtain ⟨b,z,rfl⟩:=braid_wind p u
  change a.b (braid p b * wind p z)=v-a.T (braid p b * wind p z) v
  rw [a.cross,map_mul,aw,van,mul_one,map_zero,add_zero]
  have hb:=hv ((b:DiskBraids.colored p):ColoredRoot p r)
  rw [da,db] at hb
  exact hb
end
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

section
variable {α G k V:Type*} [Group G] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  (p:List α) (f:FramedLifts.Γ p→*G)
  (R:G→*Module.End k V) (θ:α→kˣ) (ρ:DiskBraids.colored p→*Module.End k V)
  (read:∀g,R (f g)=framedAction p θ ρ g)

include read in
theorem on_braid (b:DiskBraids.colored p) : R (f (braid p b)) = ρ b:=by rw [read,framedAction_braid]

include read in
theorem on_wind (z:Latitude.Torus.Wind (Fin p.length)) :
    R (f (wind p z))=(windingScalar p θ z).val • (1:Module.End k V):=by
  rw [read]
  simpa only [map_one,one_mul] using! framedAction_pair p θ ρ 1 z

include read in
theorem split_on_X (onto:Function.Surjective f) (sem:(ordinary ρ).SplitAction):
    (ordinary R).SplitAction:=by
  intro W hw
  have t:Stable ρ W:=by
    intro b x h
    rw [←on_braid p f R θ ρ read b]
    exact hw _ x h
  obtain ⟨U,c,hu⟩:=sem W t
  refine ⟨U,c,fun g x h=>?_⟩
  obtain ⟨a,rfl⟩:=onto g
  obtain ⟨b,z,rfl⟩:=braid_wind p a
  change R _ _ ∈ U
  rw [read,framedAction_pair,LinearMap.smul_apply]
  exact U.smul_mem _ (hu b _ h)

variable (r:ℕ) (phase:∀i,θ i ^ r=1) (tor:∀b∈turns p,(ρ b)^r=1)

include phase tor read in
theorem tested_power (t:G) (ht:t∈aroundSet p f) :
    R (t^r)=1:=by
  obtain ⟨g,hg,rfl⟩:=ht
  rw [map_pow,read,framedAction_pow_forget p θ ρ r phase]
  rcases hg with (⟨u,rfl⟩|⟨i,rfl⟩)
  · rw [nodeLift,corrected,map_mul,map_inv,forget_braid,forget_wind,inv_one,mul_one]
    exact tor _ (LocalSystems.node_mem p u)
  · rw [FramedLifts.mark,forget_wind,map_one,one_pow]

include phase tor read in
theorem through_relations : relations p r f ≤ R.ker:=by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t,ht,rfl⟩
  exact MonoidHom.mem_ker.mpr (tested_power p f R θ ρ read r phase tor t ht)

end
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Constituent
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 6200

section
variable {G H k V:Type*} [Group G] [Group H] [Field k] [CharZero k] [AddCommGroup V] [Module k V]

abbrev doubledX (R:G→*Module.End k V):=
    Adjoint.dualAction (Adjoint.conjAction R)

theorem doubledX_comp (R:G→*Module.End k V) (f:H→*G):
    (doubledX R).comp f=doubledX (R.comp f):=by
  apply MonoidHom.ext
  intro g
  ext ℓ A
  change ℓ (R (f g)⁻¹ * A * R ((f g)⁻¹)⁻¹) = ℓ (R (f g⁻¹) * A * R (f (g⁻¹)⁻¹))
  simp only [map_inv,inv_inv]

variable {α:Type*} (p:List α) (f:FramedLifts.Γ p→*G)
  (R:G→*Module.End k V) (θ:α→kˣ) (ρ:DiskBraids.colored p→*Module.End k V)
  (read:∀g,R (f g)=framedAction p θ ρ g)
  (r:ℕ) (phase:∀i,θ i ^ r=1) (tor:∀b∈turns p,(ρ b)^r=1)

def raiseRep : (G ⧸ relations p r f)→*Module.End k V :=
  QuotientGroup.lift _ _ (through_relations p f R θ ρ read r phase tor)

theorem raiseRep_down :
    (raiseRep p f R θ ρ read r phase tor).comp (collapse p r f)=R:=by
  exact MonoidHom.ext fun _=>rfl

theorem factor_rigid [NeZero r] (onto:Function.Surjective f)
    (ψ:ColoredRoot p r→*Module.End k V)
    (root:∀b:DiskBraids.colored p,ψ (b:ColoredRoot p r) = ρ b)
    (rigid:Rigid (doubled p r ψ)) :
    Rigid (doubledX (raiseRep p f R θ ρ read r phase tor)):=by
  let D:=raiseRep p f R θ ρ read r phase tor
  refine orbit_rigid p r f onto _ _ rigid ?_ ?_
  · let q' : DiskBraids.colored p →* ColoredRoot p r:=QuotientGroup.mk' _
    have he:D.comp ((toRoot p r f).comp (braid p)) = ψ.comp q':=by
      apply MonoidHom.ext
      intro b
      change R (f (braid p b)) = ψ (b:ColoredRoot p r)
      exact (on_braid p f R θ ρ read b).trans (root b).symm
    have e:(doubledX D).comp ((toRoot p r f).comp (braid p)) =
        (doubledX ψ).comp q':=by rw [doubledX_comp,doubledX_comp,he]
    exact fun b=>DFunLike.congr_fun e b
  · intro z
    apply Outer.dual_trivial
    apply Outer.conj_scalar D _ (windingScalar p θ z).val
    exact on_wind p f R θ ρ read z

def factor_summand [FiniteDimensional k V] {H':Type*} [AddCommGroup H'] [Module k H'] [Nontrivial H'] (σ:G→*Module.End k H')
    [FiniteDimensional k H'] (s:Summand σ R) :
    Summand (Adjoint.adj σ)
      ((doubledX (raiseRep p f R θ ρ read r phase tor)).comp (collapse p r f)):=by
  rw [doubledX_comp,raiseRep_down]
  exact Adjoint.coefficient s

end

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
