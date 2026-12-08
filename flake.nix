{
  description = "Learn Lean 4 shell";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { self, nixpkgs, flake-utils }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = nixpkgs.legacyPackages.${system};
      in
      {
        packages.default =
          (pkgs.lean.buildLeanPackage {
            name = "LearnLean";
            roots = ["Main"];
            src = pkgs.lib.cleanSource ./.;
          })
          .executable;

        devShells.default = pkgs.mkShell {
          packages = with pkgs; [
            elan
          ];
        };
      }
    );
}
