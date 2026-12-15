using System;
using System.IO;
using UnityEditor;
using UnityEditor.Build;
using UnityEditor.Build.Reporting;
using UnityEditor.SceneManagement;
using UnityEngine;

public static class CanaryBuild
{
    public static void BuildWin64Il2Cpp()
    {
        string outputDir = GetArg("-outputDir") ?? Path.Combine(Directory.GetCurrentDirectory(), "Build");
        Directory.CreateDirectory(outputDir);
        string exePath = Path.Combine(outputDir, "Canary.exe");

        Directory.CreateDirectory("Assets/Scenes");
        string scenePath = "Assets/Scenes/Main.unity";
        var scene = EditorSceneManager.NewScene(NewSceneSetup.EmptyScene, NewSceneMode.Single);
        var root = new GameObject("CanaryRoot");
        root.AddComponent<Canary.CanaryBootstrap>();
        EditorSceneManager.SaveScene(scene, scenePath);

        PlayerSettings.allowUnsafeCode = true;
#if UNITY_2023_1_OR_NEWER
        PlayerSettings.SetScriptingBackend(NamedBuildTarget.Standalone, ScriptingImplementation.IL2CPP);
        PlayerSettings.SetManagedStrippingLevel(NamedBuildTarget.Standalone, ManagedStrippingLevel.Low);
        PlayerSettings.SetIl2CppCompilerConfiguration(NamedBuildTarget.Standalone, Il2CppCompilerConfiguration.Release);
#else
        PlayerSettings.SetScriptingBackend(BuildTargetGroup.Standalone, ScriptingImplementation.IL2CPP);
        PlayerSettings.SetManagedStrippingLevel(BuildTargetGroup.Standalone, ManagedStrippingLevel.Low);
        PlayerSettings.SetIl2CppCompilerConfiguration(BuildTargetGroup.Standalone, Il2CppCompilerConfiguration.Release);
#endif
        PlayerSettings.companyName = "Cpp2IL";
        PlayerSettings.productName = "Canary";

        var options = new BuildPlayerOptions
        {
            scenes = new[] { scenePath },
            locationPathName = exePath,
            target = BuildTarget.StandaloneWindows64,
            options = BuildOptions.None,
        };

        BuildReport report = BuildPipeline.BuildPlayer(options);
        if (report.summary.result != BuildResult.Succeeded)
        {
            Debug.LogError($"CanaryBuild FAILED: {report.summary.result} (errors={report.summary.totalErrors})");
            EditorApplication.Exit(1);
            return;
        }

        Debug.Log($"CanaryBuild SUCCEEDED: {exePath} ({report.summary.totalSize} bytes)");
        EditorApplication.Exit(0);
    }

    private static string GetArg(string name)
    {
        var args = Environment.GetCommandLineArgs();
        for (int i = 0; i < args.Length - 1; i++)
        {
            if (string.Equals(args[i], name, StringComparison.OrdinalIgnoreCase))
            {
                return args[i + 1];
            }
        }
        return null;
    }
}
