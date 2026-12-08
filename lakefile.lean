import Lake
open Lake DSL

package single_port_chirality_censorship where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib SinglePortChiralityCensorship where
  roots := #[`SinglePortChiralityCensorship]
