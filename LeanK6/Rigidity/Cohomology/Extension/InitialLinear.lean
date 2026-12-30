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

public import LeanK6.Rigidity.Cohomology.Extension.Direct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

def directSpace (O:Set (Poly J false × F)) :
    Submodule ℂ (↥(TangentBase J O)→V) where
  carrier:={s|∃f,LocalSystems.Edge.Flat D (TangentBase J O) f ∧ ∀x:↥(TangentBase J O), s x=f x.val}
  zero_mem':=by
    refine ⟨0,?_,fun _=>rfl⟩
    intro i x _ _
    simp
  add_mem':=by
    rintro u v ⟨f,k,m⟩ ⟨g,l,n⟩
    refine ⟨f+g,?_,fun z=>by rw [Pi.add_apply,m z,n z];rfl⟩
    intro i x h e
    filter_upwards [k i x h e,l i x h e] with y a b
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,a,b]
  smul_mem':=by
    rintro c u ⟨f,k,m⟩
    refine ⟨c•f,?_,fun z=>by rw [Pi.smul_apply,m z];rfl⟩
    intro i x h e
    filter_upwards [k i x h e] with y a
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,map_smul,a]

theorem linear_at (O:Set (Poly J false × F)) (op:IsOpen O)
    (f g h:FlatSection D (TangentBase J O)) (a b:ℂ)
    (eq:∀w,h.val w=a•f.val w+b•g.val w):
    ∀w,(tangentSections J r O D x T op h).val w =
      a•(tangentSections J r O D x T op f).val w+b•(tangentSections J r O D x T op g).val w:=by
  let h':=(tangentSections J r O D x T op h).val
  let f':=(tangentSections J r O D x T op f).val
  let g':=(tangentSections J r O D x T op g).val
  intro y
  obtain ⟨A,oa,ya,pa⟩:=h'.isLocallyConstant.exists_open y
  obtain ⟨B,ob,yb,pb⟩:=f'.isLocallyConstant.exists_open y
  obtain ⟨C,oc,yc,pc⟩:=g'.isLocallyConstant.exists_open y
  obtain ⟨v,hv⟩:=(tangent_filled J r O op).dense.inter_open_nonempty _ (oa.inter (ob.inter oc)) ⟨y,ya,yb,yc⟩
  change h' y = a•(f' y)+b•(g' y)
  rw [←show h' v=h' y from pa v hv.1.1,←show f' v=f' y from pb v hv.1.2.1,←show g' v=g' y from pc v hv.1.2.2]
  obtain ⟨w,hw⟩:=(tangentChart J r O).surjective ⟨v,hv.2⟩
  have ww:(tangentChart J r O w).val=v:=congrArg Subtype.val hw
  rw [←ww]
  dsimp only [h',g',f']
  rw [tangentSections_puncture,tangentSections_puncture,tangentSections_puncture,eq,map_add,map_smul,map_smul]

theorem initial_linear (O:Set (Poly J false × F)) (op:IsOpen O)
    (f g h:FlatSection D (TangentBase J O)) (a b:ℂ)
    (eq:∀w,h.val w=a•f.val w+b•g.val w):
    initial J r F D x T O op h =
      a•initial J r F D x T O op f+b•initial J r F D x T O op g:=by
  let e:=ambientRotation J r (Z:=F)
  let ρ:=tangentRep J r D x T
  let p:=ambient_stable J r O
  let A:=fun l:FlatSection D (TangentBase J O)=>record e ρ p (tangentParallelOn J r D x T O op l)
  let s:=(powerBox J r F) ⁻¹' O
  apply Subtype.ext
  change emit e ρ s 1 (A h)=a•emit e ρ s 1 (A f)+b•emit e ρ s 1 (A g)
  rw [←map_smul,←map_smul,←map_add,equal]
  have os:IsOpen s:=op.preimage (ambient_continuous J r)
  apply (portion os).mpr
  intro z hz
  change oneRead (A h).val z=a•oneRead (A f).val z+b•oneRead (A g).val z
  dsimp only [A]
  rw [read_record _ _ _ _ _ hz,read_record _ _ _ _ _ hz,read_record _ _ _ _ _ hz]
  exact linear_at J r F D x T O op f g h a b eq ⟨z,hz⟩

def directLinear (O:Set (Poly J false × F)) (op:IsOpen O):
    ↥(directSpace J F D O) ≃ₗ[ℂ] LinearMap.ker (diff J r F D x T O 0):=by
  refine { toEquiv:=initial J r F D x T O op,
           map_add':=?_,map_smul':=?_ }
  · intro f g
    have h:=initial_linear J r F D x T O op f g (f+g) 1 1 (fun z=>by rw [one_smul,one_smul];rfl)
    rwa [one_smul,one_smul] at h
  intro a f
  have h:=initial_linear J r F D x T O op f f (a•f) a 0 (fun z=>by rw [zero_smul,add_zero];rfl)
  rwa [zero_smul,add_zero] at h

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
